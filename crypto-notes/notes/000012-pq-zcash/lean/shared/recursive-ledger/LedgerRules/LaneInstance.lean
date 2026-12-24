import LedgerRules.LanePort
import LedgerRules.LaneModel
import LedgerRules.LaneSha256
/-! The lane as an instance of the port LaneB. One copy of the head's fields; the section holds its own expiry and memo. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace Lane
variable {W E : Type} [DecidableEq W] {P : Par W E}
/-- mints among the outputs, with their ids -/
def mintsOf (P : Par W E) (mu : W) : Nat → List (Out W) → List (W × Out W)
  | _, [] => []
  | j, o :: r => (if o.kind = 0 then [] else (P.h tId [mu, P.num j]).toList.map (·, o)) ++ mintsOf P mu (j + 1) r
def Item.outs : Item W E → List (Out W)
  | .tx x => x.outs | .cb o _ => o
def itemMints (P : Par W E) (y : Nat) (i : Item W E) : List (W × Out W) := (hMu P (i.eff y)).toList.flatMap (mintsOf P · 0 i.outs)
/-- all outputs with their ids -/
def idsOf (P : Par W E) (mu : W) : Nat → List (Out W) → List (W × Out W)
  | _, [] => []
  | j, o :: r => (P.h tId [mu, P.num j]).toList.map (·, o) ++ idsOf P mu (j + 1) r
def itemIds (P : Par W E) (y : Nat) (i : Item W E) : List (W × Out W) := (hMu P (i.eff y)).toList.flatMap (idsOf P · 0 i.outs)
omit [DecidableEq W] in
theorem mem_mints {mu j l m} (h : m ∈ mintsOf P mu j l) : ∃ k, l[k]? = some m.2 ∧ m.2.kind ≠ 0 ∧ P.h tId [mu, P.num (j + k)] = some m.1 := by
  induction l generalizing j with
  | nil => cases h
  | cons o r ih =>
    rcases List.mem_append.mp h with c | c
    · split at c
      · cases c
      · obtain ⟨i, a, rfl⟩ := List.mem_map.mp c; exact ⟨0, rfl, ‹_›, by simpa using a⟩
    · obtain ⟨k, a, b, d⟩ := ih c; exact ⟨k + 1, a, b, by rwa [Nat.add_right_comm, Nat.add_assoc] at d⟩
omit [DecidableEq W] in
theorem mints_nodup (N : NoCol P) (mu j l) : ((mintsOf P mu j l).map (·.1)).Nodup := by
  induction l generalizing j with
  | nil => exact .nil
  | cons o r ih =>
    rw [mintsOf, List.map_append]
    refine List.nodup_append.mpr ⟨by split <;> cases P.h tId [mu, P.num j] <;> simp, ih _, fun a ha b hb e => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hb
    obtain ⟨k, _, _, d⟩ := mem_mints hm
    split at ha <;> simp at ha
    have := (N.h ha (e ▸ d)).2; simp at this; have := N.num this; omega
theorem file_kind {mu cb j l s s'} (h : file P mu cb j l s = some s') : ∀ e ∈ s'.U, e ∈ s.U ∨ ∃ k o, l[k]? = some o ∧ (o.kind = 0 ∧ o = ⟨0, e.v, e.d, e.w⟩) ∧ P.h tId [mu, P.num (j + k)] = some e.id := by
  induction l generalizing j s with
  | nil => simp [file] at h; subst h; exact fun _ => .inl
  | cons o r ih =>
    unfold file at h
    split at h; · cases h
    have up : ∀ {e : Ent W}, (∃ k o', r[k]? = some o' ∧ (o'.kind = 0 ∧ o' = ⟨0, e.v, e.d, e.w⟩) ∧ P.h tId [mu, P.num (j + 1 + k)] = some e.id) →
        ∃ k o', (o :: r)[k]? = some o' ∧ (o'.kind = 0 ∧ o' = ⟨0, e.v, e.d, e.w⟩) ∧ P.h tId [mu, P.num (j + k)] = some e.id :=
      fun ⟨k, o', a, b, d⟩ => ⟨k + 1, o', a, b, by rwa [Nat.add_right_comm, Nat.add_assoc] at d⟩
    split at h <;> rename_i hk
    · obtain ⟨id, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      split at h2; · cases h2
      intro e he
      rcases ih h2 e he with c | c
      · rcases List.mem_cons.mp c with c | c
        · exact .inr ⟨0, o, rfl, ⟨hk, by rw [c, ← hk]⟩, by rw [c]; exact h1⟩
        · exact .inl c
      · exact .inr (up c)
    · exact fun e he => (ih h e he).imp_right up
/-- ids that an item spends or mints -/
def used (P : Par W E) (y : Nat) (i : Item W E) : List W := (itemMints P y i).map (·.1) ++ (i.eff y).ids
theorem used_step (N : NoCol P) {s s' it g} (I : Inv P s g) (h : step P s it = some s') :
    (used P s.ht it).Nodup ∧ (∀ i ∈ used P s.ht it, i ∉ g) ∧ Inv P s' (used P s.ht it ++ g) := by
  have ⟨mu, hm, I', hi, nb, u⟩ : ∃ mu, hMu P (it.eff s.ht) = some mu ∧ Inv P s' ((it.eff s.ht).ids ++ g) ∧ (∀ i ∈ (it.eff s.ht).ids, i ∈ s.U.map (·.id)) ∧
      (it.outs ≠ [] → (it.eff s.ht).ids = [] → (it.eff s.ht).bare) ∧
      ∀ a ∈ s'.U, a ∈ s.U ∨ ∃ k o, it.outs[k]? = some o ∧ (o.kind = 0 ∧ o = ⟨0, a.v, a.d, a.w⟩) ∧ P.h tId [mu, P.num (0 + k)] = some a.id := by
    cases it with
    | tx x =>
      have h' := h
      simp only [step, apply, Option.bind_eq_some_iff] at h
      obtain ⟨mu, hm, a, ha, _, _, f⟩ := h
      split at f; rotate_left; · cases f
      refine ⟨mu, hm, apply_inv N I h', apply_inputs h', fun ne k => ?_, fun e he => (file_kind f e he).imp_left fun c =>
        (spend_spec ha).1.subset (List.mem_append_right _ c)⟩
      simp only [Eff.bare, k]; simp_all [Item.eff, Item.outs, Tx.eff]
    | cb o c =>
      have h' := h
      simp only [step, close, Option.bind_eq_some_iff] at h
      obtain ⟨mu, hm, f⟩ := h
      split at f; rotate_left; · cases f
      obtain ⟨s1, f1, e⟩ := Option.bind_eq_some_iff.mp f; have k := file_kind f1; cases e
      exact ⟨mu, hm, close_inv N I h', nofun, fun ne _ => by simpa [Eff.bare, Item.eff, Item.outs] using ne, k⟩
  have nd : (it.eff s.ht).ids.Nodup := by
    have := (inputs_nodup N I (l := [it]) (s' := s') (by simp [run, h])).1
    cases it <;> simp_all [allIn, Item.eff]
  have dd := (step_dead h).2 mu hm
  have e : used P s.ht it = (mintsOf P mu 0 it.outs).map (·.1) ++ (it.eff s.ht).ids := by simp [used, itemMints, hm]
  have fr : ∀ i ∈ (mintsOf P mu 0 it.outs).map (·.1), ¬ (i ∈ g ∨ i ∈ s.U.map (·.id)) := fun i hi' => by
    obtain ⟨m, a, rfl⟩ := List.mem_map.mp hi'; obtain ⟨_, _, _, d⟩ := mem_mints a
    exact fresh N I hm (fun b => by have := (dd b).1; simp only [Dead, not_or] at this; exact ⟨this.2, by omega⟩) hi d
  rw [e, List.append_assoc]
  refine ⟨List.nodup_append.mpr ⟨mints_nodup N .., nd, fun a ha b hb c => fr a ha (.inr (c ▸ hi b hb))⟩,
    fun i c => (List.mem_append.mp c).elim (fun c d => fr i c (.inl d)) fun c => I.dis _ (hi i c), I'.nd, fun id hid c => ?_, fun id hid => ?_⟩
  · rcases List.mem_append.mp c with c | c
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hid
      rcases u a ha with d | ⟨k, o, d1, d2, d3⟩
      · exact fr _ c (.inr (List.mem_map_of_mem d))
      · obtain ⟨m, b, e⟩ := List.mem_map.mp c; obtain ⟨k', b1, b2, b3⟩ := mem_mints b
        have := (N.h d3 (e ▸ b3)).2; simp at this; have := N.num this; subst this
        rw [d1] at b1; cases b1; exact b2 d2.1
    · exact I'.dis _ hid c
  · by_cases c : id ∈ (mintsOf P mu 0 it.outs).map (·.1)
    · obtain ⟨m, a, rfl⟩ := List.mem_map.mp c; obtain ⟨_, b, _, d⟩ := mem_mints a
      refine ⟨mu, _, _, d, hm, ?_⟩
      by_cases k : (it.eff s.ht).ids = []
      · have := nb (fun z => by simp [z] at b) k; exact .inr ⟨this, (dd this).2⟩
      · obtain ⟨i, hi'⟩ := List.exists_mem_of_ne_nil _ k; exact .inl ⟨i, hi', by simp [hi']⟩
    · exact (I'.org id (hid.imp_left fun a => (List.mem_append.mp a).resolve_left c)).mono (fun _ h => h) (List.subset_append_right ..)
def blockItems (l : List (Tx W E)) (o : List (Out W)) (c : W) : List (Item W E) := l.map .tx ++ [.cb o c]
theorem used_block (N : NoCol P) {s s' l o c g} (I : Inv P s g) (h : run P s (blockItems l o c) = some s') :
    ((blockItems l o c).flatMap (used P s.ht)).Nodup ∧ (∀ i ∈ (blockItems l o c).flatMap (used P s.ht), i ∉ g) ∧
      ∃ g', Inv P s' g' ∧ ∀ i, i ∈ (blockItems l o c).flatMap (used P s.ht) ∨ i ∈ g → i ∈ g' := by
  induction l generalizing s g with
  | nil =>
    obtain ⟨s1, a, b⟩ := Option.bind_eq_some_iff.mp h; cases b
    obtain ⟨x, y, z⟩ := used_step N I a
    simp only [blockItems, List.map_nil, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ⟨x, y, _, z, fun _ => List.mem_append.mpr⟩
  | cons t r ih =>
    obtain ⟨s1, a, b⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, y, z⟩ := used_step N I a
    obtain ⟨u, v, g', w1, w2⟩ := ih z b
    rw [(apply_total P a).2] at u v w2
    show (used P s.ht (.tx t) ++ (blockItems r o c).flatMap _).Nodup ∧ (∀ i ∈ used P s.ht (.tx t) ++ (blockItems r o c).flatMap _, _) ∧
      ∃ g', _ ∧ ∀ i, i ∈ used P s.ht (.tx t) ++ (blockItems r o c).flatMap _ ∨ _ → _
    refine ⟨List.nodup_append.mpr ⟨x, u, fun a ha b hb e => v b hb (List.mem_append_left _ (e ▸ ha))⟩,
      fun i hi => (List.mem_append.mp hi).elim (y i) fun k d => v i k (List.mem_append_right _ d), g', w1, fun i hi => w2 i ?_⟩
    simp only [List.mem_append] at hi ⊢; rcases hi with (k | k) | k <;> simp [k]
/-- the first element that passes q, and the rest -/
def pick {α} (q : α → Bool) : List α → Option (α × List α)
  | [] => none
  | a :: r => if q a then some (a, r) else (pick q r).map fun y => (y.1, a :: y.2)
def ready (P : Par W E) : Nat → St W → List (Tx W E) → Option (List (Tx W E) × St W)
  | _, s, [] => some ([], s)
  | 0, _, _ => none
  | f + 1, s, l => (pick (fun x => x.ins.all fun i => s.U.any (·.id = i.id)) l).bind fun y =>
      (apply P s y.1).bind fun s' => (ready P f s' y.2).map fun z => (y.1 :: z.1, z.2)
theorem pick_perm {α q} {l : List α} {y} (h : pick q l = some y) : (y.1 :: y.2).Perm l := by
  induction l generalizing y with
  | nil => cases h
  | cons a r ih =>
    unfold pick at h; split at h
    · cases h; exact .refl _
    · obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.mp h; exact (List.Perm.swap ..).trans ((ih e).cons a)
theorem ready_run {f s l z o c} (h : ready P f s l = some z) : z.1.Perm l ∧ run P s (blockItems z.1 o c) = close P z.2 o c := by
  induction f generalizing s l z with
  | zero => cases l <;> cases h; exact ⟨.nil, by simp [blockItems, run, step]⟩
  | succ f ih =>
    cases l with
    | nil => cases h; exact ⟨.nil, by simp [blockItems, run, step]⟩
    | cons a r =>
      simp only [ready, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨y, e, s', g, z', k, rfl⟩ := h
      exact ⟨((ih k).1.cons _).trans (pick_perm e), by rw [← (ih k).2]; simp [blockItems, run, step, g]⟩
/-- the value under which an id is filed -/
def Val (P : Par W E) (i : W) (v : Nat) : Prop :=
  ∃ mu j f o, P.h tId [mu, P.num j] = some i ∧ hMu P f = some mu ∧ f.outs[j]? = some o ∧ o.v = v
theorem Val.one (N : NoCol P) {i v v'} (a : Val P i v) (b : Val P i v') : v = v' := by
  obtain ⟨_, _, _, _, a1, a2, a3, rfl⟩ := a; obtain ⟨_, _, _, _, b1, b2, b3, rfl⟩ := b
  have := id_binds N a2 b2 a1 b1; rw [a3, b3] at this; cases this; rfl
/-- e is the output that its id names (one at most, by id_binds) -/
def Fil (P : Par W E) (e : Ent W) : Prop :=
  ∃ mu j f, P.h tId [mu, P.num j] = some e.id ∧ hMu P f = some mu ∧ f.outs[j]? = some ⟨0, e.v, e.d, e.w⟩
theorem Fil.val {e} (h : Fil P e) : Val P e.id e.v := let ⟨mu, j, f, a, b, d⟩ := h; ⟨mu, j, f, _, a, b, d, rfl⟩
theorem block_tx {s s' l o c} (h : run P s (blockItems l o c) = some s') (V : ∀ e ∈ s.U, Fil P e) :
    (∀ e ∈ s'.U, Fil P e) ∧ ∀ t ∈ l, ∃ a b, ((∀ e ∈ a.U, Fil P e) ∧ a.ht = s.ht) ∧ apply P a t = some b := by
  induction l generalizing s with
  | nil =>
    obtain ⟨s1, a, b⟩ := Option.bind_eq_some_iff.mp h; cases b
    simp only [step, close, Option.bind_eq_some_iff] at a
    obtain ⟨mu, hm, f⟩ := a
    split at f; rotate_left; · cases f
    obtain ⟨s1, f1, e⟩ := Option.bind_eq_some_iff.mp f; have k := file_kind f1; cases e
    exact ⟨fun e he => (k e he).elim (V e) fun ⟨j, q, a, b, d⟩ => ⟨mu, j, _, by simpa using d, hm, b.2 ▸ a⟩, nofun⟩
  | cons x r ih =>
    obtain ⟨s1, a, b⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, v⟩ := ih b (by
      simp only [step, apply, Option.bind_eq_some_iff] at a
      obtain ⟨mu, hm, a, ha, _, _, f⟩ := a
      split at f; rotate_left; · cases f
      exact fun e he => (file_kind f e he).elim (fun c => V e ((spend_spec ha).1.subset (List.mem_append_right _ c)))
        fun ⟨j, q, a, b, d⟩ => ⟨mu, j, _, by simpa using d, hm, b.2 ▸ a⟩)
    exact ⟨u, List.forall_mem_cons.mpr ⟨⟨s, s1, ⟨V, rfl⟩, a⟩, (apply_total P a).2 ▸ v⟩⟩
theorem block_total {s s' l o c} (h : run P s (blockItems l o c) = some s') : total s' = total s + P.sub s.ht := by
  induction l generalizing s with
  | nil => obtain ⟨s1, a, b⟩ := Option.bind_eq_some_iff.mp h; cases b; exact (close_total P a).1
  | cons x r ih => obtain ⟨s1, a, b⟩ := Option.bind_eq_some_iff.mp h; rw [ih b, (apply_total P a).1, (apply_total P a).2]
theorem spend_each {α} {idOf : α → W} {ok} {l : List α} {U r} (h : spend idOf ok l U = some r) : ∀ i ∈ l, ∃ e ∈ r.1, e.id = idOf i ∧ ok e i = true := by
  induction l generalizing U r with
  | nil => nofun
  | cons a t ih =>
    simp only [spend, Option.bind_eq_some_iff] at h
    obtain ⟨z, h1, h2⟩ := h
    split at h2; rotate_left; · cases h2
    obtain ⟨_, h3, e⟩ := Option.bind_eq_some_iff.mp h2; cases e
    exact List.forall_mem_cons.mpr ⟨⟨z.1, .head _, (take_mem h1).1, ‹_›⟩, fun i m => let ⟨e, a, b⟩ := ih h3 i m; ⟨e, .tail _ a, b⟩⟩
theorem apply_facts {s s' x} (h : apply P s x = some s') {val : W → Nat} (V : ∀ e ∈ s.U, val e.id = e.v) :
    (vO x.outs + x.dn ≤ x.vin + x.up ∧ x.vin = ((x.ins.map (·.id)).map val).sum) ∧
    ∃ mu, hMu P x.eff = some mu ∧ ∀ i ∈ x.ins, ∃ e ∈ s.U, e.id = i.id ∧ keyOk P s.ht mu e i = true := by
  simp only [apply, Option.bind_eq_some_iff] at h
  obtain ⟨mu, hm, a, ha, _, _, f⟩ := h
  split at f; rotate_left; · cases f
  rename_i k; exact ⟨⟨k.2.2.2, by
    rw [← k.2.2.1, ← (spend_spec ha).2.1, List.map_map]
    exact congrArg _ (List.map_congr_left fun e he => (V e ((spend_spec ha).1.subset (List.mem_append_left _ he))).symm)⟩, mu, hm,
    fun i m => let ⟨e, a, b⟩ := spend_each ha i m; ⟨e, (spend_spec ha).1.subset (List.mem_append_left _ a), b⟩⟩
omit [DecidableEq W] in
theorem mints_sub (mu j l) : ((mintsOf P mu j l).map (·.2)).Sublist l := by
  induction l generalizing j with
  | nil => exact .slnil
  | cons o r ih =>
    rw [mintsOf, List.map_append]; split
    · exact (ih _).cons _
    · cases P.h tId [mu, P.num j]; exact (ih _).cons _; exact (ih _).cons₂ _
end Lane

namespace LedgerRules.ChainCircuits.TransparentLane
open _root_.Lane
variable {W E : Type} [DecidableEq W]
structure Sec (E : Type) where
  (vin exp memo : Nat)
  ins : List (In Nat E)
  outs : List (Out Nat)
/-- one entry a head; sections with no bundle, by rising mu; height, coinbase; last, the state after the block -/
structure Wire (E : Type) where
  tied : List (Option (Sec E))
  free : List (Sec E)
  (y extra : Nat)
  cb : List (Out Nat)
  cnt : Nat                           -- the pool counter
  st : Nat
structure Cf (W E : Type) where
  P : _root_.Lane.Par Nat E           -- lane words are numbers
  (up : W → Nat) (dn : Nat → W)
  branch : Nat → Nat
  word : Bytes → W                    -- SHA-256 when instantiated
  dec : Bytes → Option (Wire E)       -- with the caps on weight
  off : Nat := 0                      -- a test switch that removes a check
variable (o : Ops W) (c : Cf W E)
def Sec.dig (x : Sec E) : Option Nat := (hMu c.P ⟨x.vin, x.ins.map (·.id), x.outs, 0, 0, x.exp, x.memo⟩).bind fun d => c.P.h 15 [d]
def Sec.ctx (x : Sec E) (y : Nat) (m : W) : Option Nat := c.P.h 16 [c.branch y, x.memo, c.up m]
def Sec.tx (x : Sec E) (y : Nat) (m : W) (vbal : Int) (fee : Nat) : Tx Nat E :=
  ⟨x.vin, x.ins, x.outs, vbal.toNat, (-vbal).toNat, fee, x.exp, (x.ctx c y m).getD 0⟩
def isMint (q : Out Nat) : Bool := q.kind != 0
def conv (l : List (Nat × Out Nat)) : List (Nat × W × U) := (l.filter (isMint ·.2)).map fun m => (m.1, c.dn m.2.w, .ofNat m.2.v)
def item (x : Nat × Bool × Sec E) (m : W) (v : Int) : Item Nat E := if x.2.1 then .cb x.2.2.outs x.2.2.memo else .tx (x.2.2.tx c x.1 m v 0)
def idsX (x : (Nat × Bool × Sec E) × W × Int) := itemIds c.P x.1.1 (item c x.1 x.2.1 x.2.2)
/-- all hashes of a section are defined (words below 2^256) -/
def whole (x : (Nat × Bool × Sec E) × W × Int) : Bool := (x.1.2.2.dig c).isSome && (x.1.2.2.ctx c x.1.1 x.2.1).isSome && (idsX c x).length == x.1.2.2.outs.length
def readB (lb : Bytes) : List (Option (Nat × Bool × Sec E)) × List (Nat × Bool × Sec E) := ((c.dec lb).map fun b =>
  (b.tied.map (·.map (b.y, false, ·)), b.free.map (b.y, false, ·) ++ [(b.y, true, ⟨vO b.cb, b.y, b.extra, [], b.cb⟩)])).getD ([], [])
/-- the reading: (height, coinbase?, section) -/
def reads : Reads W where
  Sec := Nat × Bool × Sec E
  dig x := c.dn ((x.2.2.dig c).getD 0)
  ids x := x.2.2.ins.map (·.id)
  vin x := x.2.2.vin
  out x := vO (x.2.2.outs.filter (!isMint ·))
  mints m v x := conv c (itemMints c.P x.1 (item c x m v))
  read := readB c
def nil : Sec E := ⟨0, 0, 0, [], []⟩
def txs (b : Wire E) (hs : List (LHead W)) : List (Tx Nat E) := (hs.zip b.tied).map (fun z => (z.2.getD nil).tx c b.y z.1.txid z.1.vbal z.1.fee) ++
  b.free.map fun x => x.tx c b.y (c.dn ((x.dig c).getD 0)) 0 0
def rising : List Nat → Bool
  | a :: b :: r => a < b && rising (b :: r) | _ => true
def or (k : Ck) : Option α → Except Ck α | some a => .ok a | none => .error k
def need' (k : Ck) (n : Nat) (b : Bool) : Except Ck Unit := or k (if b || c.off == n then some () else none)
def hEnt (e : Ent Nat) : Option Nat := c.P.h 17 [e.id, e.v, e.d, e.w, e.ht, e.cb.toNat]
/-- a sparse tree by id, top bit first; a lone entry is its own root -/
def tr : Nat → List (Ent Nat) → Option Nat
  | _, [] => c.P.h 0 [] | _, [e] => hEnt c e | 0, _ => none
  | d + 1, l => (tr d (l.filter (!·.id.testBit d))).bind fun a => (tr d (l.filter (·.id.testBit d))).bind fun b => c.P.h 0 [a, b]
/-- a kept mu as an entry: expiry in the top 32 bits of the place (expiries of 32 bits only) -/
def kept (m : Nat × Nat) : Ent Nat := ⟨2 ^ 224 * m.2 + m.1 % 2 ^ 224, 0, 0, m.1, m.2, false⟩
def stDig (s : _root_.Lane.St Nat) : Option Nat := (tr c 256 s.U).bind fun a =>
  (tr c 256 (s.seen.map kept)).bind fun m => c.P.h 18 [a, m]
def iss (n : Nat) : Nat := c.P.sub (1 + n)
noncomputable def val (i : Nat) : Nat := Classical.epsilon (Val c.P i)
def block (s : _root_.Lane.St Nat) (n : Nat) (lb : Bytes) (hs : List (LHead W)) (ms : List (Nat × W × U)) : Except Ck (_root_.Lane.St Nat) := do
  let y : LBlk W := (lb, hs, ms)
  let b ← or .count (c.dec lb)
  need' c .expiry 1 (b.y == s.ht && b.y == 1 + n)
  need' c (.slot 2) 2 ((reads c).tie o y)
  need' c .count 4 (((reads c).secs y).all (whole c) && b.free.all (!·.ins.isEmpty) &&
    rising (((txs c b hs).drop hs.length).map fun x => (hMu c.P x.eff).getD 0))
  let z ← or .lnFund (ready c.P (txs c b hs).length s (txs c b hs))
  let t ← or .lnFund (close c.P z.2 b.cb b.extra)
  need' c (.slot 3) 3 (ms == (reads c).owed y)
  need' c .lnPool 5 (y.leaves ≤ s.B && (t.B : Int) == s.B + worth ((reads c).owed y) - y.leaves)   -- the pool counter
  need' c (.slot 7) 6 ((((reads c).secs y).map ((reads c).out ·.1)).sum + worth ((reads c).owed y) ≤ ((txs c b hs).map (·.vin)).sum + y.leaves + iss c n)
  need' c (.slot 8) 7 (b.cnt == t.B && stDig c t == some b.st)
  pure t
def laneBuilt : LaneB W := { S := _root_.Lane.St Nat, Un := _root_.Lane.St Nat, init := .empty, block := block o c, word := c.word, mark := id, undo := fun _ u => u }   -- a copy here; in an implementation, a log
/-- Id i left: a witness q in the bytes of a block of ch passed, at that height, against the entry filed under i,
    on a message mu that holds m. Who can make that: Lane.opens_via, quorum. -/
def Sg (ch : List (LBlk W)) (i : Nat) (m : W) : Prop := ∃ y r b, y :: r <:+ ch ∧ c.dec y.1 = some b ∧ ∃ t ∈ txs c b y.2.1, ∃ q ∈ t.ins, ∃ mu e z,
  c.P.h 16 [c.branch b.y, z, c.up m] = some t.ctx ∧ hMu c.P t.eff = some mu ∧ q.id = i ∧ e.id = i ∧ Fil c.P e ∧ keyOk c.P (1 + r.length) mu e q = true

variable {o c}
theorem bind_ok {k} {a : Option α} {f : α → Except Ck β} {y} (h : (or k a >>= f) = .ok y) : ∃ x, a = some x ∧ f x = .ok y := by
  cases a with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩
theorem need_ok (on : c.off = 0) {k n b} {f : Unit → Except Ck β} {y} (h : (need' c k (n + 1) b >>= f) = .ok y) : b = true ∧ f () = .ok y := by
  obtain ⟨_, a, e⟩ := bind_ok h; exact ⟨by simpa [on] using a, e⟩
structure Acc (o : Ops W) (c : Cf W E) (s : _root_.Lane.St Nat) (n : Nat) (y : LBlk W) (t : _root_.Lane.St Nat) (b : Wire E) : Prop where
  dec : c.dec y.1 = some b
  ht : b.y = s.ht ∧ b.y = 1 + n
  tie : (reads c).tie o y = true
  ctx : ∀ x ∈ (reads c).secs y, whole c x = true
  run : ∃ ord, ord.Perm (txs c b y.2.1) ∧ run c.P s (blockItems ord b.cb b.extra) = some t
  owed : y.2.2 = (reads c).owed y
  pool : y.leaves ≤ s.B ∧ (t.B : Int) = s.B + worth y.2.2 - y.leaves
  src : (((reads c).secs y).map ((reads c).out ·.1)).sum + worth y.2.2 ≤ ((txs c b y.2.1).map (·.vin)).sum + y.leaves + iss c n
  tail : b.cnt = t.B ∧ stDig c t = some b.st
/-- An accepted block is a run of the lane (so all the lane's theorems apply) on the tied sections. -/
theorem block_ok (on : c.off = 0) {s n} {y : LBlk W} {s'} (h : block o c s n y.1 y.2.1 y.2.2 = .ok s') : ∃ b, Acc o c s n y s' b := by
  obtain ⟨b, h1, h⟩ := bind_ok h; obtain ⟨g1, h⟩ := need_ok on h; obtain ⟨g2, h⟩ := need_ok on h
  obtain ⟨g4, h⟩ := need_ok on h; obtain ⟨z, h4, h⟩ := bind_ok h; obtain ⟨t, h5, h⟩ := bind_ok h
  obtain ⟨g3, h⟩ := need_ok on h; obtain ⟨g5, h⟩ := need_ok on h; obtain ⟨g6, h⟩ := need_ok on h; obtain ⟨g7, h⟩ := need_ok on h; cases h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at g1 g3 g4 g5 g6 g7
  exact ⟨b, h1, g1, g2, List.all_eq_true.mp g4.1.1, ⟨z.1, (ready_run (o := b.cb) (c := b.extra) h4).1, (ready_run h4).2.trans h5⟩, g3, ⟨g5.1, g3 ▸ g5.2⟩, g3 ▸ g6, g7⟩
def secsOf (c : Cf W E) (b : Wire E) (hs : List (LHead W)) : List ((Nat × Bool × Sec E) × W × Int) :=
  (hs.zip b.tied).filterMap (fun z => z.2.map fun x => ((b.y, false, x), z.1.txid, z.1.vbal)) ++ (b.free.map (fun x => ((b.y, false, x), c.dn ((x.dig c).getD 0), 0)) ++
    [((b.y, true, ⟨vO b.cb, b.y, b.extra, [], b.cb⟩), c.dn ((Sec.dig c ⟨vO b.cb, b.y, b.extra, [], b.cb⟩).getD 0), 0)])
theorem secs_eq {y : LBlk W} {b} (d : c.dec y.1 = some b) : (reads c).secs y = secsOf c b y.2.1 := by
  show (List.filterMap (fun z : LHead W × Option (Nat × Bool × Sec E) => z.2.map (·, z.1.txid, z.1.vbal)) (y.2.1.zip (readB c y.1).1) ++
    List.map (fun x : Nat × Bool × Sec E => (x, c.dn ((x.2.2.dig c).getD 0), (0 : Int))) (readB c y.1).2) = _
  simp [readB, d, secsOf, List.zip_map_right, List.filterMap_map, Function.comp_def]
/-- the read sections are the items of the run, but for empty ones -/
theorem secs_items (b : Wire E) (hs t) : (blockItems (txs c b hs) b.cb b.extra).flatMap (used c.P t) = (secsOf c b hs).flatMap fun x => used c.P t (item c x.1 x.2.1 x.2.2) := by
  simp only [blockItems, txs, secsOf, List.map_append, List.flatMap_append, List.flatMap_map, List.append_assoc]
  congr 1
  induction hs.zip b.tied with
  | nil => rfl
  | cons z r ih =>
    obtain ⟨h, _ | x⟩ := z
    · rw [List.flatMap_cons, ih]; simp [used, itemMints, Item.outs, Item.eff, Tx.eff, Sec.tx, nil, mintsOf]
    · rw [List.flatMap_cons, ih]; rfl
theorem sec_tx {b : Wire E} {hs x} (hx : x ∈ secsOf c b hs) : x.1.1 = b.y ∧ ((x.1.2.1 = true ∧ x.1.2.2.vin = vO x.1.2.2.outs ∧ x.1.2.2.ins = [] ∧ x.2.2 = 0) ∨
    (x.1.2.1 = false ∧ ∃ g, x.1.2.2.tx c b.y x.2.1 x.2.2 g ∈ txs c b hs)) := by
  simp only [secsOf, List.mem_append, List.mem_filterMap, List.mem_map, List.mem_singleton] at hx
  rcases hx with ⟨⟨h, _ | z⟩, a, e⟩ | ⟨z, a, rfl⟩ | rfl
  · cases e
  · cases e; exact ⟨rfl, .inr ⟨rfl, h.fee, List.mem_append_left _ (List.mem_map.mpr ⟨_, a, rfl⟩)⟩⟩
  · exact ⟨rfl, .inr ⟨rfl, 0, List.mem_append_right _ (List.mem_map.mpr ⟨_, a, rfl⟩)⟩⟩
  · exact ⟨rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
theorem secs_last (b : Wire E) (hs) : ∃ l z, secsOf c b hs = l ++ [z] ∧ (∀ x ∈ l, x.1.2.1 = false) ∧ z.1.2.2.ins = [] ∧ ((txs c b hs).map (·.vin)).sum = (l.map (·.1.2.2.vin)).sum := by
  refine ⟨_, _, (List.append_assoc ..).symm, fun x hx => ?_, rfl, ?_⟩
  · simp only [List.mem_append, List.mem_filterMap, List.mem_map, Option.map_eq_some_iff] at hx
    rcases hx with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · simp only [txs, List.map_append, List.sum_append, List.map_map, Function.comp_def, Sec.tx]
    congr 1
    induction hs.zip b.tied with
    | nil => rfl
    | cons z r ih => obtain ⟨h, _ | x⟩ := z <;> rw [List.map_cons, List.sum_cons, ih] <;> simp [nil]
theorem worth_le {l : List (Nat × Out Nat)} {r} (h : (l.map (·.2)).Sublist r) : vO (r.filter (!isMint ·)) + worth (conv c l) ≤ vO r := by
  generalize e : l.map (·.2) = l' at h
  induction h generalizing l with
  | slnil => cases l <;> simp_all [vO, worth, conv]
  | cons a _ ih => have := ih e; simp only [List.filter_cons]; split <;> simp [vO] at * <;> omega
  | cons_cons a _ ih =>
    cases l with
    | nil => cases e
    | cons m l =>
      injection e with e1 e2; have := ih e2; subst e1
      have : (UInt64.ofNat m.2.v).toNat ≤ m.2.v := by simp; exact Nat.mod_le ..
      cases k : isMint m.2 <;> simp [vO, worth, conv, k] at * <;> omega
theorem sub_flat {α β} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, (f a).Sublist (g a)) : (l.flatMap f).Sublist (l.flatMap g) := by
  induction l with
  | nil => exact .slnil
  | cons a r ih => exact (h a (.head _)).append (ih fun x m => h x (.tail _ m))
/-- The duties. Off collisions in the table, from the empty state. -/
theorem laneBuilt_paid (on : c.off = 0) (N : NoCol c.P)
    {ch s} (h : (laneBuilt o c).Run ch s) {n} (hn : ch <:+ n) :
    Paid o (reads c) (Sg c n) (val c) (iss c) ch ∧ ((s.B : Int) = pooled ch ∧ ∀ e ∈ s.U, Fil c.P e) ∧
      ∃ g, Inv c.P s g ∧ ∀ i, i ∈ ch.flatMap (reads c).ins ∨ i ∈ ch.flatMap (·.2.2.map (·.1)) → i ∈ g := by
  induction h with
  | nil => exact ⟨⟨nofun, nofun, nofun, nofun, ⟨.nil, .nil⟩, by simp⟩, ⟨rfl, nofun⟩, [], inv0, by simp⟩
  | @cons ch s y s' _ a ih =>
    obtain ⟨p, ⟨pb, V⟩, g, I, sub⟩ := ih ((List.suffix_cons ..).trans hn)
    obtain ⟨b, A⟩ := block_ok on a
    obtain ⟨ord, pm, rn⟩ := A.run
    obtain ⟨u1, u2, g', I', u3⟩ := used_block N I rn
    have se := secs_eq A.dec
    have pm' : ((blockItems ord b.cb b.extra).flatMap (used c.P s.ht)).Perm ((secsOf c b y.2.1).flatMap fun x => used c.P s.ht (item c x.1 x.2.1 x.2.2)) :=
      secs_items (c := c) b y.2.1 s.ht ▸ ((pm.map _).append_right _).flatMap_right _
    have s1 : ((reads c).ins y).Sublist ((secsOf c b y.2.1).flatMap fun x => used c.P s.ht (item c x.1 x.2.1 x.2.2)) := by
      rw [Reads.ins, se]
      refine sub_flat fun x hx => .trans ?_ (List.sublist_append_right ..)
      show (x.1.2.2.ins.map (·.id)).Sublist _
      rcases (sec_tx hx).2 with k | ⟨k, _⟩
      · simp [k.2.2.1]
      · simp [item, k, Item.eff, Tx.eff, Sec.tx]
    have s2 : (y.2.2.map (·.1)).Sublist ((secsOf c b y.2.1).flatMap fun x => used c.P s.ht (item c x.1 x.2.1 x.2.2)) := by
      rw [A.owed, Reads.owed, se]
      show ((List.flatMap (fun x : (Nat × Bool × Sec E) × W × Int => (reads c).mints x.2.1 x.2.2 x.1) _).map _).Sublist _
      rw [List.map_flatMap]
      refine sub_flat fun x hx => .trans ?_ (List.sublist_append_left ..)
      show ((conv c (itemMints c.P x.1.1 _)).map (·.1)).Sublist _
      rw [(sec_tx hx).1, A.ht.1, conv, List.map_map]; exact List.filter_sublist.map _
    have nd : ∀ {l r : List Nat}, l.Sublist _ → r.Nodup → (∀ i ∈ r, i ∈ g) → (l ++ r).Nodup := fun a b d =>
      List.nodup_append.mpr ⟨(pm'.nodup u1).sublist a, b, fun i hi j hj e => u2 i (pm'.symm.subset (a.subset hi)) (e ▸ d j hj)⟩
    obtain ⟨V', bt⟩ := block_tx rn V
    have tx : ∀ t ∈ txs c b y.2.1, (vO t.outs + t.dn ≤ t.vin + t.up ∧ t.vin = ((t.ins.map (·.id)).map (val c)).sum) ∧
        ∃ mu, hMu c.P t.eff = some mu ∧ ∀ i ∈ t.ins, ∃ e, Fil c.P e ∧ e.id = i.id ∧ keyOk c.P s.ht mu e i = true := fun t m => by
      obtain ⟨_, _, ⟨v, e⟩, f⟩ := bt t (pm.symm.subset m)
      obtain ⟨a, mu, hm, k⟩ := apply_facts f (val := val c) fun e he => (Classical.epsilon_spec ⟨_, (v e he).val⟩).one N (v e he).val
      exact ⟨a, mu, hm, fun i m => let ⟨z, z1, z2⟩ := k i m; ⟨z, v z z1, e ▸ z2⟩⟩
    refine ⟨⟨List.forall_mem_cons.2 ⟨A.tie, p.tie⟩, List.forall_mem_cons.2 ⟨?_, p.fund⟩, List.forall_mem_cons.2 ⟨fun x hx i hi => ?_, p.sig⟩,
      List.forall_mem_cons.2 ⟨A.owed, p.owed⟩, ⟨nd s1 p.once.1 fun i h => sub i (.inl h), nd s2 p.once.2 fun i h => sub i (.inr h)⟩, fun z r e => ?_⟩,
      ⟨by rw [A.pool.2, pb]; simp [pooled]; omega, V'⟩, g', I', fun i hi => u3 i ?_⟩
    · refine List.all_eq_true.mpr fun x hx => decide_eq_true ?_
      · have k := worth_le (c := c) (l := itemMints c.P x.1.1 (item c x.1 x.2.1 x.2.2)) (r := x.1.2.2.outs) (by
          have : (item c x.1 x.2.1 x.2.2).outs = x.1.2.2.outs := by unfold item; split <;> simp [Item.outs, Sec.tx]
          unfold itemMints; rw [this]; cases hMu c.P _ <;> simp [mints_sub])
        refine Int.le_trans k ?_
        show _ ≤ ((x.1.2.2.vin : Nat) : Int) + _
        rcases (sec_tx (se ▸ hx)).2 with u | ⟨_, _, u⟩
        · rw [u.2.1, u.2.2.2]; omega
        · obtain ⟨⟨u, _⟩, _⟩ := tx _ u; simp only [Sec.tx] at u; omega
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hi
      rcases (sec_tx (se ▸ hx)).2 with u | ⟨_, _, u⟩
      · rw [u.2.2.1] at hq; cases hq
      · obtain ⟨_, mu, hm, k⟩ := tx _ u
        obtain ⟨e, e0, e1, e2⟩ := k q hq
        have w := A.ctx x hx; simp only [whole, Bool.and_eq_true, (sec_tx (se ▸ hx)).1] at w
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp w.1.2
        exact ⟨y, ch, b, hn, A.dec, _, u, q, hq, mu, e, _, ht.trans (by simp [Sec.tx, ht]), hm, rfl, e1, e0, A.ht.2 ▸ A.ht.1 ▸ e2⟩
    · rcases List.suffix_cons_iff.1 e with e | e
      · cases e
        obtain ⟨l, z, e, l1, l2, l3⟩ := secs_last (c := c) b y.2.1
        have k : ∀ x ∈ l, x.1.2.2.vin = ((x.1.2.2.ins.map (·.id)).map (val c)).sum := fun x hx => by
          rcases (sec_tx (e ▸ List.mem_append_left _ hx)).2 with u | ⟨_, _, u⟩
          · simp [l1 x hx] at u
          · exact (tx _ u).1.2
        refine ⟨pb ▸ A.pool.1, Bool.and_eq_true_iff.mpr ⟨?_, decide_eq_true (Int.le_trans A.src ?_)⟩⟩
        · rw [se, e]
          show List.all (List.zipIdx (l ++ [z])) (fun (x, i) => x.1.2.2.vin == ((x.1.2.2.ins.map (·.id)).map (val c)).sum ||
            (x.1.2.2.ins.map (·.id)).isEmpty && i + 1 == (l ++ [z]).length && !(readB c y.1).2.isEmpty) = true
          rw [List.zipIdx_append, List.all_append, Bool.and_eq_true]
          exact ⟨List.all_eq_true.mpr fun x hx => Bool.or_eq_true_iff.mpr (.inl (beq_iff_eq.mpr (k _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx))))),
            by simp [l2, readB, A.dec]⟩
        · have : (((reads c).ins y).map (val c)).sum = (l.map (·.1.2.2.vin)).sum := by
            rw [Reads.ins, se, e]
            show ((List.flatMap (fun x : (Nat × Bool × Sec E) × W × Int => x.1.2.2.ins.map (·.id)) (l ++ [z])).map _).sum = _
            clear e l1 l3
            induction l with
            | nil => simp [l2]
            | cons x r ih => rw [List.cons_append, List.flatMap_cons, List.map_append, List.sum_append, ih fun x m => k x (.tail _ m), ← k x (.head _)]; rfl
          rw [this, l3]; exact Int.le_refl _
      · exact p.pool z r e
    · simp only [List.flatMap_cons, List.mem_append] at hi
      rcases hi with (k | k) | k | k
      · exact .inl (pm'.symm.subset (s1.subset k))
      · exact .inr (sub i (.inl k))
      · exact .inl (pm'.symm.subset (s2.subset k))
      · exact .inr (sub i (.inr k))
/-- value outside the pool: entries and open fees -/
def laneValue (s : _root_.Lane.St Nat) : Int := total s - s.B
theorem outside_pos (s) : 0 ≤ laneValue s := by
  unfold laneValue total; omega
/-- FUNDING (LaneFunds with I, ok trivial, and equality), with no hypothesis on hashes or signatures. -/
theorem laneBuilt_funds (on : c.off = 0) {l n lb hs ms l'} (h : (laneBuilt o c).block l n lb hs ms = .ok l') :
    laneValue l' + ((ms.map (·.2.2.toNat)).sum : Nat) = laneValue l + (hs.map fun h => h.vbal + (h.fee : Int)).sum + (c.P.sub (1 + n) : Nat) := by
  obtain ⟨b, A⟩ := block_ok (y := (lb, hs, ms)) on h
  obtain ⟨_, _, rn⟩ := A.run
  have w : worth ms = ((ms.map (·.2.2.toNat)).sum : Nat) := by clear A h; induction ms <;> simp_all [worth]
  have := A.pool.2; have t := block_total rn
  rw [← A.ht.1, A.ht.2] at t; simp only [laneValue, LBlk.leaves, t, w] at *; omega
/-- The digest binds the section; mu binds the bundle's txid. -/
theorem dig_binds (N : NoCol c.P) {x x' : Sec E} {d} (h : x.dig c = some d) (h' : x'.dig c = some d) :
    x.vin = x'.vin ∧ x.exp = x'.exp ∧ x.memo = x'.memo ∧ x.ins.map (·.id) = x'.ins.map (·.id) ∧ x.outs = x'.outs := by
  obtain ⟨a, h1, h2⟩ := Option.bind_eq_some_iff.mp h; obtain ⟨a', h3, h4⟩ := Option.bind_eq_some_iff.mp h'
  have := (N.h h2 h4).2; simp at this; subst this
  have := mu_inj N h1 h3; simp_all
theorem mu_binds (N : NoCol c.P) {t t' : Tx Nat E} {mu a b a' b' m m'} (h : hMu c.P t.eff = some mu) (h' : hMu c.P t'.eff = some mu)
    (g : c.P.h 16 [a, b, c.up m] = some t.ctx) (g' : c.P.h 16 [a', b', c.up m'] = some t'.ctx) : c.up m = c.up m' := by
  have e : t.ctx = t'.ctx := congrArg (·.ctx) (mu_inj N h h')
  have := (N.h g (e ▸ g')).2; simp_all
/-- JOIN: the tail of the bytes fixes entries and kept mu. -/
theorem ent_binds (N : NoCol c.P) {x y a} (p : hEnt c x = some a) (q : hEnt c y = some a) : x = y := by
  have := (N.h p q).2; obtain ⟨_, _, _, _, _, x6⟩ := x; obtain ⟨_, _, _, _, _, y6⟩ := y
  cases x6 <;> cases y6 <;> simp_all
theorem tr_cases {d l a} (h : tr c d l = some a) : (l = [] ∧ c.P.h 0 [] = some a) ∨ (∃ e, l = [e] ∧ hEnt c e = some a) ∨ ∃ k x y, d = k + 1 ∧
    tr c k (l.filter (!·.id.testBit k)) = some x ∧ tr c k (l.filter (·.id.testBit k)) = some y ∧ c.P.h 0 [x, y] = some a := by
  match d, l with
  | _, [] => exact .inl ⟨rfl, by rwa [tr] at h⟩
  | _, [e] => exact .inr (.inl ⟨e, rfl, by rwa [tr] at h⟩)
  | 0, _ :: _ :: _ => simp [tr] at h
  | k + 1, _ :: _ :: _ =>
    rw [tr] at h
    · simp only [Option.bind_eq_some_iff] at h; obtain ⟨x, p, y, q, r⟩ := h; exact .inr (.inr ⟨k, x, y, rfl, p, q, r⟩)
    all_goals simp
theorem tr_binds (N : NoCol c.P) {d l l' a} (h : tr c d l = some a) (h' : tr c d l' = some a) : l.Perm l' := by
  induction d generalizing l l' a with
  | zero =>
    rcases tr_cases h with ⟨rfl, p⟩ | ⟨e, rfl, p⟩ | ⟨_, _, _, z, _⟩ <;> rcases tr_cases h' with ⟨rfl, q⟩ | ⟨e', rfl, q⟩ | ⟨_, _, _, z', _⟩ <;>
      first | omega | exact .refl _ | exact ent_binds N p q ▸ .refl _ | exact absurd (N.h p q).1 (by decide)
  | succ k ih =>
    rcases tr_cases h with ⟨rfl, p⟩ | ⟨e, rfl, p⟩ | ⟨_, x, y, z, p1, p2, p⟩ <;> rcases tr_cases h' with ⟨rfl, q⟩ | ⟨e', rfl, q⟩ | ⟨_, x', y', z', q1, q2, q⟩ <;>
      try first | exact .refl _ | exact ent_binds N p q ▸ .refl _ | exact absurd (N.h p q).1 (by decide) | exact absurd (N.h p q).2 (List.cons_ne_nil _ _) | exact absurd (N.h q p).2 (List.cons_ne_nil _ _)
    cases z; cases z'; have := (N.h p q).2; simp at this; obtain ⟨rfl, rfl⟩ := this
    exact (List.filter_append_perm _ l).symm.trans (((ih p2 q2).append (ih p1 q1)).trans (List.filter_append_perm _ l'))
theorem st_binds (N : NoCol c.P) {s s' d} (h : stDig c s = some d) (h' : stDig c s' = some d) : s.U.Perm s'.U ∧ s.seen.Perm s'.seen := by
  simp only [stDig, Option.bind_eq_some_iff] at h h'
  obtain ⟨a, h2, m, h3, h5⟩ := h; obtain ⟨a', g2, m', g3, g5⟩ := h'
  have := (N.h h5 g5).2; simp at this; obtain ⟨rfl, rfl⟩ := this
  exact ⟨tr_binds N h2 g2, by simpa [kept, Function.comp_def] using (tr_binds N h3 g3).map fun e => (e.w, e.ht)⟩

/-! On bytes. H: the lane's hash, SHA-256, distinct from the pool's (tags 216 + t: the model has t = 1 to 11, the header word 12 to 14, the layers above the model 0 and 15 to 20; those layers also use tags 256 and 257, and 300 to 306 for keys); B: the calls that the node may make. -/
open Codec in
def outC : Codec (Out Nat) := ((le 1).prod ((le 8).prod ((le 12).prod (le 32)))).map (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩) (fun x => (x.kind, x.v, x.d, x.w)) fun _ _ => rfl
open Codec in
def pathC : Codec (List (Bool × Nat)) := (list 1 (bool.prod (le 32))).guard (·.length ≤ 7)
open Codec in
def triC : Codec (Tri Nat Bytes) := (pathC.prod ((le 1).prod ((le 32).prod (list 4 byte)))).map (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩)
  (fun x => (x.path, x.alg, x.key, x.ev)) fun _ _ => rfl
open Codec in
def inC : Codec (In Nat Bytes) := ((le 32).prod ((le 32).prod ((le 1).prod ((le 32).prod ((le 4).prod (pathC.prod (list 1 triC))))))).map
  (fun p => ⟨p.1, p.2.1, ⟨p.2.2.1, p.2.2.2.1, p.2.2.2.2.1⟩, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩) (fun x => (x.id, x.t, x.leaf.th, x.leaf.kr, x.leaf.abs, x.path, x.tris)) fun _ _ => rfl
open Codec in
def secC : Codec (Sec Bytes) := ((le 8).prod ((le 4).prod ((le 32).prod ((list 2 inC).prod (list 2 outC))))).map
  (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩) (fun x => (x.vin, x.exp, x.memo, x.ins, x.outs)) fun _ _ => rfl
open Codec in
def wireC : Codec (Wire Bytes) := ((list 4 (optC secC)).prod ((list 4 secC).prod ((le 4).prod ((le 32).prod ((list 2 outC).prod ((le 32).prod (le 32))))))).map
  (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩) (fun x => (x.tied, x.free, x.y, x.extra, x.cb, x.cnt, x.st)) fun _ _ => rfl
def hB (H : Nat → List W4 → W4) (B : Nat × List W4 → Bool) (t : Nat) (l : List Nat) : Option Nat :=
  if l.all (· < 2 ^ 256) && B (216 + t, l.map .ofNat) then some (H (216 + t) (l.map .ofNat)).toNat else none
/-- third word of the header, under t = 12 to 14: H(H(sections, witnesses), counter, digest) -/
def wordB (H : Nat → List W4 → W4) (lb : Bytes) : W4 := match wireC.parse lb with
  | some b => H 228 [H 229 (toWords (wireC.enc { b with cnt := 0, st := 0 })), H 230 [.ofNat b.cnt], .ofNat b.st] | none => .z
/-- No collision among the calls in B (NC.inj) is NoCol. -/
theorem noCol_of {P : _root_.Lane.Par Nat E} {H} {D : List (Nat × List W4)} (e : P.h = hB H (D.contains ·)) (n : P.num = id)
    (inj : ∀ a ∈ D, ∀ b ∈ D, H a.1 a.2 = H b.1 b.2 → a = b) : NoCol P := by
  refine ⟨fun {t l t' l' w} a b => ?_, fun h => by simpa [n] using h⟩
  rw [e] at a b
  obtain ⟨a1, a⟩ := Option.ite_none_right_eq_some.mp a; obtain ⟨b1, b⟩ := Option.ite_none_right_eq_some.mp b
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem] at a1 b1
  have k := inj _ a1.2 _ b1.2 (by have := congrArg W4.ofNat ((Option.some.inj a).trans (Option.some.inj b).symm); simpa only [W4.ofNat_toNat] using this)
  have back : ∀ l : List Nat, (∀ x ∈ l, x < 2 ^ 256) → (l.map W4.ofNat).map W4.toNat = l := fun l h => by
    rw [List.map_map]; exact (List.map_congr_left fun x m => W4.toNat_ofNat (h x m)).trans (List.map_id _)
  injection k with k1 k2
  exact ⟨by omega, by rw [← back l a1.1, k2, back l' b1.1]⟩
/-- SHA-256 of a 64 B tag block and 32 B words -/
def shaH (net t : Nat) (l : List W4) : W4 := .ofNat (Codec.ofLE (sha256 (Codec.toLE 32 t ++ Codec.toLE 32 net ++ l.flatMap (·.bytes))))
#guard (sha256 [97, 98, 99]).take 4 == [0xba, 0x78, 0x16, 0xbf] && (sha256 (List.replicate 64 97)).take 3 == [0xff, 0xe0, 0x54]
#print axioms noCol_of
#print axioms laneBuilt_paid
#print axioms laneBuilt_funds
end LedgerRules.ChainCircuits.TransparentLane
