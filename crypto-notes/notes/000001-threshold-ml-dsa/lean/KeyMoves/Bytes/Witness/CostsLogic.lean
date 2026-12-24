import KeyMoves.Bytes.Witness.Short

/-! # Rules that count the calls of honest code -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common
variable {T : Sorts} {F : Frame T} {α β X Y : Type}

section
variable {Q : Type} {R : Q → Type} (o : Q → Bool)
/-- At most `n` marked calls on each path, and the result meets `post`. -/
def Spent : Prog Q R α → ℕ → (α → Prop) → Prop
  | .ret a, _, post => post a
  | .draw _ k, n, post => ∀ b, Spent (k b) n post
  | .ask x k, n, post => (o x).toNat ≤ n ∧ ∀ r, Spent (k r) (n - (o x).toNat) post
variable {o}
theorem Spent.le {p : Prog Q R α} {n n' post} (h : Spent o p n post) (l : n ≤ n') : Spent o p n' post := by
  induction p generalizing n n' with
  | ret a => exact h
  | draw _ k ih => exact fun b => ih b (h b) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem Spent.bind {p : Prog Q R α} {f : α → Prog Q R β} {n n' mid post} (h : Spent o p n mid) (hf : ∀ a, mid a → Spent o (f a) n' post) :
    Spent o (p.bind f) (n + n') post := by
  induction p generalizing n with
  | ret a => exact (hf a h).le (Nat.le_add_left ..)
  | draw _ k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => (ih r (h.2 r)).le (by have := h.1; omega)⟩
theorem Spent.calls {p : Prog Q R α} {n post} (h : Spent o p n post) : p.Calls o n := by
  induction p generalizing n with
  | ret a => trivial
  | draw _ k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end

/-- A count of calls. A call for an encapsulation costs at most 1, and each other call at most `u`. -/
structure Meter (F : Frame T) where
  (o : Call F → Bool) (u : ℕ)
  other : ∀ c, c.encaps = false → (o c).toNat ≤ u
variable (M : Meter F)
def Pays (c : Code F α) (n : ℕ) (post : α → Prop) : Prop := Spent M.o c.run n fun x => ∀ a ∈ x, post a
abbrev Costs (c : Code F α) (n : ℕ) : Prop := Pays M c n fun _ => True
/-- A bound on a length. -/
def Up (n k : ℕ) : Prop := n ≤ k

variable {M}
namespace Pays
variable {c d : Code F α} {f : α → Code F β} {mid : α → Prop} {post : β → Prop} {n n' k : ℕ}
theorem le (h : Pays M c n mid) (l : n ≤ n') : Pays M c n' mid := Spent.le h l
theorem pure {a : α} (h : mid a) : Pays M (pure a) 0 mid := fun _ e => Option.some.inj e ▸ h
theorem failure : Pays M failure 0 mid := fun _ e => nomatch e
theorem refuse : Pays M Alternative.failure n mid := fun _ e => nomatch e
theorem bind (h : Pays M c n mid) (hf : ∀ a, mid a → Pays M (f a) n' post) : Pays M (c >>= f) (n + n') post :=
  Spent.bind h fun | none, _ => fun _ e => nomatch e | some a, h => hf a (h a rfl)
theorem seq (h : Costs M c n) (hf : ∀ a, Pays M (f a) n' post) : Pays M (c >>= f) (n + n') post := h.bind fun a _ => hf a
theorem after (h : Pays M c 0 mid) (hf : ∀ a, mid a → Pays M (f a) n post) : Pays M (c >>= f) n post := (h.bind hf).le (Nat.zero_add _).le
theorem map {g : α → β} (h : Pays M c n fun a => post (g a)) : Pays M (g <$> c) n post := by
  rw [← bind_pure_comp]; exact h.bind fun _ => pure
theorem mono {mid' : α → Prop} (h : Pays M c n mid) (i : ∀ a, mid a → mid' a) : Pays M c n mid' := by
  rw [← bind_pure c]; exact h.bind fun a e => pure (i a e)
theorem costs (h : Pays M c n mid) : Costs M c n := h.mono fun _ _ => trivial
theorem guard (p : Prop) [Decidable p] : Pays M (guard p) 0 fun _ => p := by
  unfold _root_.guard; split
  exacts [pure ‹_›, failure]
theorem need (x : Option α) : Pays M (need x) 0 (x = some ·) := fun _ e => e
theorem left (h : Pays M c n mid) : Pays M c (max n n') mid := h.le (le_max_left ..)
theorem right (h : Pays M c n' mid) : Pays M c (max n n') mid := h.le (le_max_right ..)
theorem orElse (h : Pays M c 0 mid) (h' : Pays M d 0 mid) : Pays M (c <|> d) 0 mid := Spent.bind (n' := 0) h fun | none, _ => h' | some _, h => h
theorem ite (p : Prop) [Decidable p] (h : Pays M c n mid) (h' : Pays M d n' mid) : Pays M (if p then c else d) (max n n') mid := by
  split; exacts [h.left, h'.right]
theorem mapM {g : X → Code F α} {l : List X} (hl : Up l.length k) (h : ∀ x ∈ l, Costs M (g x) n) : Pays M (l.mapM g) (k * n) fun out => Up out.length k := by
  have : Pays M (l.mapM g) (l.length * n) fun out => out.length = l.length := by
    clear hl
    induction l with
    | nil => exact le (pure rfl) (Nat.zero_le _)
    | cons a l ih =>
      rw [List.mapM_cons]
      exact ((h a (by simp)).seq fun _ => (ih fun x hx => h x (by simp [hx])).bind fun _ e => pure (congrArg (· + 1) e)).le (by simp [Nat.add_mul, Nat.add_comm])
  exact (this.mono fun _ e => e.trans_le hl).le (Nat.mul_le_mul_right _ hl)
theorem loop {g : X → Code F α} {l : List X} {f : List α → Code F β} (hl : Up l.length k) (h : ∀ x ∈ l, Costs M (g x) n)
    (hf : ∀ out, Up out.length k → Pays M (f out) n' post) : Pays M (l.mapM g >>= f) (k * n + n') post := (mapM hl h).bind hf
end Pays

section
variable {n k : ℕ}
theorem costs_pure (a : α) : Costs M (pure a) 0 := .pure trivial
theorem costs_guard (p : Prop) [Decidable p] : Costs M (guard p) 0 := (Pays.guard p).costs
theorem costs_need (x : Option α) : Costs M (need x) 0 := (Pays.need x).costs
theorem costs_map {g : α → β} {c : Code F α} (h : Costs M c n) : Costs M (g <$> c) n := .map h
theorem costs_mapM {g : X → Code F α} {l : List X} (hl : Up l.length k) (h : ∀ x ∈ l, Costs M (g x) n) : Costs M (l.mapM g) (k * n) := (Pays.mapM hl h).costs
theorem costs_all {g : X → Code F Bool} {l : List X} (hl : Up l.length k) (h : ∀ x ∈ l, Costs M (g x) n) : Costs M (all l g) (k * n) := by
  refine .le (n := l.length * n) ?_ (Nat.mul_le_mul_right _ hl)
  unfold all; clear hl
  induction l with
  | nil => exact (costs_pure _).le (Nat.zero_le _)
  | cons a l ih =>
    exact (Pays.seq (.seq (h a (by simp)) fun _ => costs_guard _) fun _ => ih fun x hx => h x (by simp [hx])).le (by simp [Nat.add_mul, Nat.add_comm])
theorem costs_ask (c : Call F) (h : c.encaps = false) : Costs M (ask c) M.u := ⟨M.other c h, fun _ _ _ => trivial⟩
theorem costs_one (c : Call F) : Costs M (ask c) 1 := ⟨Bool.toNat_le _, fun _ _ _ => trivial⟩
theorem costs_val (z) : Costs M (ask (.val z)) M.u := costs_ask _ rfl
theorem costs_str (x) : Costs M (str x) M.u := costs_map (costs_ask _ rfl)
theorem costs_hash (w) : Costs M (hash w) M.u := costs_str _
theorem costs_prf (s w) : Costs M (prf s w) (2 * M.u) := .le (.seq (costs_hash _) fun _ => costs_map (costs_str _)) (by omega)
theorem costs_value (s w) : Costs M (value s w) (2 * M.u) := .le (.seq (costs_hash _) fun _ => costs_val _) (by omega)
theorem costs_mac (s w) : Costs M (mac s w) (2 * M.u) := .le (.seq (costs_hash _) fun _ => costs_str _) (by omega)
theorem costs_sign (p w) : Costs M (sign p w) (2 * M.u) := .le (.seq (costs_hash _) fun _ => costs_ask _ rfl) (by omega)
theorem costs_signed (ev K j w) : Costs M (signed ev K j w) (2 * M.u) :=
  .le (.seq (costs_need _) fun _ => .seq (costs_hash _) fun _ => costs_ask _ rfl) (by omega)
theorem costs_tagged (ev s w) : Costs M (tagged ev s w) (3 * M.u) := .le (.seq (costs_hash _) fun _ => .seq (costs_mac ..) fun _ => costs_pure _) (by omega)
theorem pays_cover (s) {ks} (h : Up ks.length k) : Pays M (cover s ks) (k * M.u) fun out => Up out.length k :=
  .mapM (List.length_zipIdx.trans_le h) fun _ _ => costs_map (costs_str _)
theorem costs_cover (s) {ks} (h : Up ks.length k) : Costs M (cover s ks) (k * M.u) := (pays_cover s h).costs
theorem costs_encaps (P p own K j m) : Costs M (encaps P p own K j m) 1 := by
  refine .after (costs_guard _) fun _ _ => ?_
  dsimp only; split
  exacts [.seq (costs_one _) fun _ => costs_pure _, .seq (costs_map (costs_one _)) fun _ => costs_pure _]
theorem costs_decaps (p c) : Costs M (decaps p c) M.u := by unfold decaps; split; exacts [costs_map (costs_ask _ rfl), .refuse]
theorem costs_coins (P p own K j m) : Costs M (coins P p own K j m) 1 := by unfold coins; split; exacts [costs_one _, costs_map (costs_one _)]
theorem costs_fresh (x p m) : Costs M (fresh x p m) M.u := costs_map (costs_str _)
theorem costs_nonce (p m) : Costs M (nonce p m) M.u := costs_map (costs_fresh ..)
theorem costs_halves (s v nc i j ct) : Costs M (halves s v nc i j ct) (4 * M.u) :=
  .le (.seq (costs_prf ..) fun _ => .seq (costs_prf ..) fun _ => costs_pure _) (by omega)
theorem costs_sentLeaf (v nc x) : Costs M (sentLeaf v nc x) (2 * M.u) := .le (.seq (costs_str _) fun _ => .seq (costs_str _) fun _ => costs_pure _) (by omega)
theorem costs_saltOf (p rid K j) : Costs M (saltOf p rid K j) (3 * M.u) := .le (.seq (costs_fresh ..) fun _ => costs_prf ..) (by omega)
theorem costs_runKey (r l) : Costs M (runKey r l) (4 * M.u) := by
  unfold runKey; split
  exacts [.le (.seq (costs_prf ..) fun _ => .seq (costs_prf ..) fun _ => costs_pure _) (by omega), (costs_pure _).le (Nat.zero_le _)]
theorem costs_tags (r s) {x} (h : Up x.length k) : Costs M (tags r s x) (k * (2 * M.u)) :=
  costs_mapM ((List.length_filterMap_le ..).trans h) fun _ _ => costs_mac ..
theorem costs_hears (ev r s l x) : Costs M (hears ev r s l x) (3 * M.u) := .after (costs_need _) fun _ _ => .after (costs_need _) fun _ _ => costs_tagged ..
theorem costs_kappa (r l) : Costs M (kappa r l) (6 * M.u) := .le (.seq (costs_runKey ..) fun _ => costs_prf ..) (by omega)
theorem costs_pairKey (r l) : Costs M (pairKey r l) (6 * M.u) := .le (.seq (costs_runKey ..) fun _ => costs_prf ..) (by omega)
theorem costs_stream (r l g x) : Costs M (stream r l g x) (8 * M.u) := .le (.seq (costs_kappa ..) fun _ => costs_prf ..) (by omega)
/-- All nodes are tops, and there are at most `k`. -/
def Flat (y : Layout) (k : ℕ) : Prop := y.nodes.length ≤ k ∧ ∀ W, y.parent W = none
theorem costs_nodeKey (r) {y} (h : Flat y k) (came m W) : Costs M (nodeKey r y came (m + 1) W) (8 * M.u) := by
  unfold nodeKey; split
  · exact (costs_pure _).le (Nat.zero_le _)
  · rw [h.2]; exact .le (.seq (costs_kappa ..) fun _ => costs_prf ..) (by omega)
theorem Flat.members {y} (h : Flat y k) : Up y.members.length k := (List.length_filter_le ..).trans h.1
theorem costs_entry (r) {y} (h : Flat y k) (l) : Costs M (entry r y l) ((k + 8) * M.u) :=
  .le (.seq (costs_mapM ((List.length_filter_le ..).trans h.members) fun _ _ => costs_map (costs_str _)) fun _ => .seq (costs_pairKey ..) fun _ =>
    .seq (costs_str _) fun _ => .seq (costs_hash _) fun _ => costs_pure _) (by linarith)
theorem costs_suOf (K kind L heard list) : Costs M (suOf K kind L heard list) (2 * M.u) := .le (.seq (costs_hash _) fun _ => costs_hash _) (by omega)
theorem costs_kid (b g) : Costs M (kid b g) (3 * M.u) := .le (.seq (costs_suOf ..) fun _ => costs_hash _) (by omega)
theorem up_range {m : ℕ} (h : Up m k) : Up (List.range m).length k := List.length_range.trans_le h
theorem pays_dealt (R s) {f f'} (h : Up f k) (h' : Up f' k) (l) :
    Pays M (dealt R s f f' l) ((k + 1) * (k + 3) * (2 * M.u)) fun x => Up x.1.length (k + 1) := by
  have one (w) {Z : Type} (g : Val (On T) → Z) : Costs M (g <$> value s w) (2 * M.u) := costs_map (costs_value ..)
  have s := up_range (Nat.succ_le_succ h); have s' := up_range (Nat.succ_le_succ h')
  unfold dealt; dsimp only; split
  · exact .le (.loop s' (fun _ _ => costs_map (costs_mapM s' fun _ _ => one ..)) fun _ e => .pure e) (by nlinarith [Nat.zero_le (k * M.u)])
  · exact .le (.seq (one ..) fun _ => .seq (costs_mapM (up_range h) fun _ _ => one ..) fun _ => .seq (costs_mapM s fun _ _ => one ..) fun _ =>
      .pure (Nat.le_add_left ..)) (by nlinarith [Nat.zero_le (k * M.u), Nat.zero_le (k * k * M.u)])
theorem costs_pads (r l i j) {c} (h : Up c k) : Costs M (pads r l i j c) ((k + 3) * (2 * M.u)) :=
  .le (.seq (costs_runKey ..) fun _ => .seq (costs_mapM (up_range h) fun _ _ => costs_map (costs_value ..)) fun _ => .seq (costs_value ..) fun _ =>
    costs_pure _) (by linarith)
theorem costs_seedHash (p m me) : Costs M (seedHash p m me) (3 * M.u) :=
  .le (.seq (costs_fresh ..) fun _ => .seq (costs_nonce ..) fun _ => costs_map (costs_str _)) (by omega)
theorem costs_sealOf (s c) : Costs M (sealOf s c) M.u := costs_map (costs_str _)
theorem costs_meets (s j x salt c) : Costs M (meets s j x salt c) M.u := .seq (costs_sealOf ..) fun _ => costs_pure _
theorem costs_drawn {Z : Type} [AddCommGroup Z] [Module T.A Z] (s R su) {y} (h : Flat y k) (j use) (part : Val (On T) → Z) :
    Costs M (drawn s R su y j use part) (k * (2 * M.u)) := costs_map (costs_mapM ((List.length_filter_le ..).trans h.members) fun _ _ => costs_map (costs_value ..))
theorem costs_padding {Z : Type} [AddCommGroup Z] (s su) {l} (h : Up l.length k) (j use) (part : Val (On T) → Z) :
    Costs M (padding s su l j use part) (k * (2 * M.u)) := costs_map (costs_mapM ((List.length_filter_le ..).trans h) fun _ _ => costs_map (costs_value ..))
theorem costs_ownValue (w) : Costs M (ownValue w) (2 * M.u) := .le (.seq (costs_hash _) fun _ => costs_val _) (by omega)

theorem up_succ (h : Up n k) : Up (n + 1) (k + 1) := Nat.succ_le_succ h
theorem up_filter {l : List X} {p} (h : Up l.length k) : Up (l.filter p).length k := (List.length_filter_le ..).trans h
theorem up_filterMap {l : List X} {p : X → Option Y} (h : Up l.length k) : Up (l.filterMap p).length k := (List.length_filterMap_le ..).trans h
theorem up_map {l : List X} {g : X → Y} (h : Up l.length k) : Up (l.map g).length k := (List.length_map ..).trans_le h
theorem up_append {l l' : List X} {k'} (h : Up l.length k) (h' : Up l'.length k') : Up (l ++ l').length (k + k') := List.length_append.trans_le (Nat.add_le_add h h')
theorem up_rising {S} (h : Up #S k) : Up (rising S).length k := (length_rising S).trans_le h
theorem up_listed {S} {x : ℕ → X} (h : Up #S k) : Up (listed S x).length k := up_map (up_rising h)
theorem up_roles {S S' k'} (h : Up #S k) (h' : Up #S' k') : Up (roles S S').length (k + k') := up_append (up_map (up_rising h)) (up_map (up_rising h'))
theorem up_empty : Up #(∅ : Finset ℕ) 0 := le_rfl
theorem up_single (x : X) : Up [x].length 1 := le_rfl
theorem up_erase {S : Finset ℕ} {j} (h : Up #S k) : Up #(S.erase j) k := card_erase_le.trans h
theorem up_all {K : Com (On T)} (h : Up K.N k) : Up #K.all k := K.card_all.trans_le h
theorem up_f {K : Com (On T)} (h : Up K.N k) : Up K.f k := le_trans (by unfold Com.f Com.threshold; omega) h
theorem up_nodes {y} (h : Flat y k) : Up y.nodes.length k := h.1
theorem up_part {y L g x} (h : Flat y k) : Up (Layout.part y L g x).length k := up_filter h.1
theorem up_width {b : Bool} (h : Up n k) : Up (if b then n + 1 else 1) (k + 1) := by split; exacts [up_succ h, Nat.le_add_left ..]
end

end KeyMoves.Bytes.Witness
