import MoulinHelped.Adaptive.OnBytes.Proof.LinkNameRight
/-! # The relation between the unseeded safe over the ideal ring and level 2 -/
open Common
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Name
open Classical Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Name
open Shared.Gauss hiding Dig
variable {G : Setup} {k : Kit G} {s : Safe G} {ρ : Ring G} {t : HiddenStore G} {g : Log}

abbrev TL := Tab VL
abbrev TR := Tab (Two Cell.Ans Names.Ans)
def PairVal (ed : List Edge) (key : ℕ → Lv Bytes) (T' : TR) (b : Bytes) (e : ℕ ⊕ Bytes) : Prop :=
  e.elim (fun c => c ∈ ed.map (·.1.1) ∧ Known νR (key c) b T') (· = b)
def NameVal (len : ℕ) (name : ℕ → Lv Bytes) (T' : TR) (b : Bytes) (e : ℕ ⊕ Bytes) : Prop :=
  e.elim (fun c => c < len ∧ Known νR (name c) b T') (· = b)
def ItemVal (md : List (Capsule G)) (o : Option (Party G)) (len : ℕ) (name : ℕ → Lv Bytes) (T' : TR) (x e : ℕ ⊕ Bytes) : Prop :=
  x.elim (fun n => ∃ c ∈ md[n]?, o = some c.sender ∧ e = .inr c.coins) (NameVal len name T' · e)
def SrcRel (md : List (Capsule G)) (len : ℕ) (name : ℕ → Lv Bytes) (T' : TR) (x y : Source G) : Prop :=
  y.owner = x.owner ∧ y.hedge = x.hedge ∧ y.coin = x.coin ∧ List.Forall₂ (ItemVal md x.owner len name T') x.items y.items
abbrev nameAt (t : HiddenStore G) : ℕ → Lv Bytes := nm (keyOf t) t.made
structure Sym (s : Safe G) (ρ : Ring G) (t : HiddenStore G) (tried : List (ℕ × Bytes)) : Prop where
  seeds : t.seeds = ρ.seeds
  cts : t.cts = ρ.made.map fun c => (c.host, c.ct)
  caps : t.caps = ρ.made.map fun c => (c.sender, c.key)
  down : t.down = ρ.down
  shownK : t.shownKems = ρ.shown
  tried : tried = ρ.tried.map fun x => (x.1.val, x.2)
  apart : Apart0 ρ
  shown : t.disclosed = []
  kems : t.kems = s.kems
  hedge : t.hedge = s.hedge
  owner : t.owner = s.owner
  pos : t.pos = s.pos
  pairsOf : t.pairsOf = s.pairsOf
  namesOf : t.namesOf = s.namesOf
  opened : t.opened = s.opened.map fun x => (x.1, x.2.1)
  fixed : t.fixed = s.opened.map fun x => ((3, x.2.1, label "source", x.2.2.1), .head x.2.2.2, 0)
  once : (s.opened.map (·.2.1)).Nodup ∧ ∀ x ∈ s.opened, ∃ y ∈ s.sources[x.2.1]?, y.coin ≠ none
  last : s.pos < 2 ^ 25 → ∃ y ∈ s.sources.getLast?, y.owner = s.owner
  edges : (t.edges.map (·.1.1)).Nodup
  halves : t.halves.map (·.1) = t.edges.map (·.1.1)
  keysShown : ∀ c, c ∈ t.shownPairs.map (·.1) ↔ c ∈ t.edges.map (·.1.1) ∧ c ∈ t.shownKems
  made : ∀ x ∈ t.made, x.1.1 ∈ t.edges.map (·.1.1) ∧ x.2 < t.names.length ∧ ∀ x' ∈ t.made, x.2 = x'.2 → x.1 = x'.1
  len : t.pairs.length = t.pairsOf.length
  owned : ∀ x ∈ t.pairs.zip t.pairsOf, ∀ c, x.1 = .inl c → ∃ y ∈ ρ.made[c]?, x.2 = some y.sender ∨ x.2 = some y.host
def NotPair (f : Fun) : Prop := ∀ key y, f ≠ .prf key (label "pair") y
structure Same (T : TL) (T' : TR) : Prop where
  pub : ∀ f, NotPair f → T' (.inl (.pub f)) = T (.inl (.inl f))
  src : ∀ n y, T' (.inl (.own (3, n, label "source", y))) = T (.inl (.inr (n, y)))
  key : ∀ key y, T' (.inl (.pub (.prf key (label "pair") y))) = T (.inr (.inl key, y))
  cap : ∀ n y, T' (.inl (.own (0, n, label "pair", y))) = T (.inr (.inr n, y))
structure Know (s : Safe G) (ρ : Ring G) (t : HiddenStore G) (T' : TR) : Prop where
  keyed : ∀ c ∈ t.edges.map (·.1.1), ∃ b, Known νR (keyOf t c) b T'
  half : ∀ e ∈ t.edges, ∀ a, e.2.1 = .inl a → a ∉ t.shownKems → ∃ u : Stream, Known νR (own (0, a, label "pair", e.2.2)) u T' ∧
    t.halves.lookup e.1.1 = some (u.read 0 64)
  pairs : List.Forall₂ (PairVal t.edges (keyOf t) T') s.pairs t.pairs
  names : List.Forall₂ (NameVal t.names.length (nameAt t) T') s.names t.names
  sources : List.Forall₂ (SrcRel ρ.made t.names.length (nameAt t) T') s.sources t.sources
structure Tabs (s : Safe G) (ρ : Ring G) (t : HiddenStore G) (T : TL) (T' : TR) : Prop where
  same : Same T T'
  nameNone : ∀ c, t.names.length ≤ c → T' (.inr (.name c)) = none
  know : Know s ρ t T'
section
variable {ed ed' : List Edge} {key key' name name' : ℕ → Lv Bytes} {len len' : ℕ} {T T' : TR} {md md' : List (Capsule G)}
theorem PairVal.move {b e} (u : PairVal ed key T b e) (sub : ed.map (·.1.1) ⊆ ed'.map (·.1.1))
    (kp : ∀ c ∈ ed.map (·.1.1), ∀ b, Known νR (key c) b T → Known νR (key' c) b T') : PairVal ed' key' T' b e := by
  cases e; exacts [⟨sub u.1, kp _ u.1 _ u.2⟩, u]
theorem NameVal.move {b e} (u : NameVal len name T b e) (le : len ≤ len')
    (kp : ∀ c < len, ∀ b, Known νR (name c) b T → Known νR (name' c) b T') : NameVal len' name' T' b e := by
  cases e; exacts [⟨u.1.trans_le le, kp _ u.1 _ u.2⟩, u]
theorem SrcRel.move {x y} (u : SrcRel md len name T x y) (pre : md <+: md') (le : len ≤ len')
    (kp : ∀ c < len, ∀ b, Known νR (name c) b T → Known νR (name' c) b T') : SrcRel md' len' name' T' x y :=
  ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.imp fun a e r => by
    cases a with
    | inl n =>
      obtain ⟨c, m, r⟩ := r; obtain ⟨l, rfl⟩ := pre
      exact ⟨c, by rw [Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 m).1]; exact m, r⟩
    | inr b => exact NameVal.move r le kp⟩
theorem known_of_bind {β γ : Type} {p : Lv β} {f : β → Lv γ} {b c} (u : Known νR (p >>= f) c T) (w : Known νR p b T) : Known νR (f b) c T :=
  fun T' e => by have := u T' e; rwa [lazyT_bind, w T' e, PMF.pure_bind] at this
theorem known_one {β : Type} {p : Lv β} {b b'} (u : Known νR p b T) (w : Known νR p b' T) : b = b' := by
  have := (u T (Ext.refl T)).symm.trans (w T (Ext.refl T))
  have m : (b, T) ∈ (PMF.pure (b', T)).support := this ▸ by simp
  exact congrArg Prod.fst (by simpa using m : (b, T) = (b', T))
/-- Names keep their bytes when pair keys do. -/
theorem nm_move {made made' : List ((ℕ × Bytes) × ℕ)} (keyed : ∀ x ∈ made, ∃ b, Known νR (key x.1.1) b T ∧ Known νR (key' x.1.1) b T)
    {c} (find : made'.find? (·.2 = c) = made.find? (·.2 = c)) {b} (u : Known νR (nm key made c) b T) : Known νR (nm key' made' c) b T := by
  unfold nm at *; rw [find]
  cases e : made.find? (·.2 = c) with
  | none => rwa [e] at u
  | some x =>
    rw [e] at u; obtain ⟨b₀, k₀, k₁⟩ := keyed x (List.mem_of_find?_eq_some e)
    have u' : Known νR (key x.1.1 >>= fun b => (fun u : Stream => u.read 0 64) <$> pub (.prf b (label "run") x.1.2)) b T := by
      refine Eq.mp (congrArg (Known νR · b T) ?_) u; exact Law.bind_assoc ..
    have v := k₁.bind (f := fun b => (fun u : Stream => u.read 0 64) <$> pub (.prf b (label "run") x.1.2)) (known_of_bind u' k₀)
    refine Eq.mp (congrArg (Known νR · b T) ?_) v; exact (Law.bind_assoc ..).symm
end
theorem Know.mono {T T'} (u : Know s ρ t T) (x : Common.Ext T T') : Know s ρ t T' :=
  ⟨fun c m => (u.keyed c m).imp fun _ r => r.mono x, fun e m a ea n => (u.half e m a ea n).imp fun _ r => ⟨r.1.mono x, r.2⟩,
    u.pairs.imp fun _ _ r => r.move (fun _ m => m) fun _ _ _ r => r.mono x, u.names.imp fun _ _ r => r.move le_rfl fun _ _ _ r => r.mono x,
    u.sources.imp fun _ _ r => r.move (List.prefix_refl _) le_rfl fun _ _ _ r => r.mono x⟩
theorem cellT {z : (Fun ⊕ ℕ × Bytes) ⊕ PairPoint} {c : Cell} (m : VL z → c.Ans) (law : (νL z).map m = c.law)
    (tab : ∀ T T', Same T T' → T' (.inl c) = (T z).map m) (keep : ∀ T T' v, Same T T' → Same (put T z v) (put T' (.inl c) (m v))) :
    Twins νL νR (Tabs s ρ t) (.ask z fun v => .ret (m v)) (.ask (.inl c) fun v => .ret v) :=
  Twins.read (ν := νL) (ν' := νR) (z := z) (z' := Sum.inl c) m (fun v => v) m law (fun _ => rfl) (fun T T' u => tab T T' u.same) fun T T' v u e =>
    ⟨keep T T' v u.same, fun a h => by rw [put_ne _ _ (by simp), u.nameNone a h], u.know.mono (put_ext (by rw [tab T T' u.same, e]; rfl) _)⟩
theorem pubT {f : Fun} (n : NotPair f) : Twins νL νR (Tabs s ρ t) (rd f) (pub f) := by
  refine cellT (z := .inl (.inl f)) (c := .pub f) (fun v => v) (PMF.map_id _) (fun T T' u => ?_) fun T T' v u => ⟨fun f' n' => ?_, fun a y => ?_, fun a y => ?_, fun a y => ?_⟩
  · rw [u.pub f n]; cases T (.inl (.inl f)) <;> rfl
  · by_cases c : f' = f
    · subst c; rw [put_self, put_self]
    · rw [put_ne _ _ (by simpa using c), put_ne _ _ (by simpa using c), u.pub f' n']
  · rw [put_ne _ _ (by simp), put_ne _ _ (by simp), u.src]
  · rw [put_ne _ _ (by simpa using (n a y).symm), put_ne _ _ (by simp), u.key]
  · rw [put_ne _ _ (by simp), put_ne _ _ (by simp), u.cap]
theorem srcT (n y) : Twins νL νR (Tabs s ρ t) (src (n, y)) (own (3, n, label "source", y)) := by
  refine cellT (z := .inl (.inr (n, y))) (c := .own (3, n, label "source", y)) (fun v => v) (PMF.map_id _) (fun T T' u => ?_)
    fun T T' v u => ⟨fun f' n' => ?_, fun a y' => ?_, fun a y => ?_, fun a y => ?_⟩
  · rw [u.src]; cases T (.inl (.inr (n, y))) <;> rfl
  · rw [put_ne _ _ (by simp), put_ne _ _ (by simp), u.pub f' n']
  · by_cases c : (a, y') = (n, y)
    · cases c; rw [put_self, put_self]
    · rw [put_ne _ _ (by simpa using c), put_ne _ _ (by simpa using c), u.src]
  · rw [put_ne _ _ (by simp), put_ne _ _ (by simp), u.key]
  · rw [put_ne _ _ (by simp), put_ne _ _ (by simp), u.cap]
theorem readT (z : PairPoint) : Twins νL νR (Tabs s ρ t) (cellL z) (readR z) := by
  rcases z with ⟨key | n, y⟩
  · refine cellT (z := .inr (.inl key, y)) (c := .pub (.prf key (label "pair") y)) (fun v => v) (PMF.map_id _) (fun T T' u => ?_)
      fun T T' v u => ⟨fun f' n' => ?_, fun a y' => ?_, fun a y' => ?_, fun a y => ?_⟩
    · rw [u.key]; cases T (.inr (.inl key, y)) <;> rfl
    · rw [put_ne _ _ (by simpa using n' key y), put_ne _ _ (by simp), u.pub f' n']
    · rw [put_ne _ _ (by simp), put_ne _ _ (by simp), u.src]
    · by_cases c : (a, y') = (key, y)
      · cases c; rw [put_self, put_self]
      · rw [put_ne _ _ (by simpa using c), put_ne _ _ (by simpa using c), u.key]
    · rw [put_ne _ _ (by simp), put_ne _ _ (by simp), u.cap]
  · refine cellT (z := .inr (.inr n, y)) (c := .own (0, n, label "pair", y)) (fun v => v) (PMF.map_id _) (fun T T' u => ?_)
      fun T T' v u => ⟨fun f' n' => ?_, fun a y' => ?_, fun a y' => ?_, fun a y' => ?_⟩
    · rw [u.cap]; cases T (.inr (.inr n, y)) <;> rfl
    · rw [put_ne _ _ (by simp), put_ne _ _ (by simp), u.pub f' n']
    · rw [put_ne _ _ (by simp), put_ne _ _ (by simp), u.src]
    · rw [put_ne _ _ (by simp), put_ne _ _ (by simp), u.key]
    · by_cases c : (a, y') = (n, y)
      · cases c; rw [put_self, put_self]
      · rw [put_ne _ _ (by simpa using c), put_ne _ _ (by simpa using c), u.cap]
variable {tr : List (ℕ × Bytes)} (h : Sym s ρ t tr)
include h
theorem own_kem (n y) : cells (t.own (0, n, label "pair", y)) = readR (.inr n, y) := by
  have : t.fixed.lookup ((0, n, label "pair", y) : Place) = none := by
    rw [h.fixed, List.lookup_eq_none_iff]; intro a ma; obtain ⟨a, -, rfl⟩ := List.mem_map.1 ma; simp
  unfold HiddenStore.own; rw [this]; rfl
theorem secret_eq (n) : t.secret n = ρ.made[n]?.elim [] (·.key) := by
  unfold HiddenStore.secret; rw [h.caps, List.getElem?_map]; cases ρ.made[n]? <;> rfl
theorem ask_pair (key y) : cells (t.ask (.prf key (label "pair") y)) = readR (ρ.point true key y) := by
  have e : t.kemOf key y = ρ.shown.find? fun n => true ∧ ∃ c ∈ ρ.made[n]?, c.key = key ∧ c.ct ∈ tails y := by
    unfold HiddenStore.kemOf; rw [h.shownK]
    refine congrArg (List.find? · _) (funext fun n => ?_)
    rw [secret_eq h, h.cts, List.getElem?_map]; cases ρ.made[n]? <;> simp
  unfold HiddenStore.ask Ring.point; dsimp only; rw [if_pos rfl, e]
  cases ρ.shown.find? fun n => decide (true ∧ ∃ c ∈ ρ.made[n]?, c.key = key ∧ c.ct ∈ tails y)
  exacts [rfl, own_kem h ..]
theorem kemAt_eq (e y) : cells (t.kemAt e y) = readR (kemPt ρ e (encode y)) := by
  cases e with
  | inr b => exact ask_pair h ..
  | inl c =>
    simp only [HiddenStore.kemAt, kemPt, Sum.elim_inl, Ring.under, h.shownK, true_and]
    by_cases m : c ∈ ρ.shown
    · rw [if_pos m, if_neg (not_not.2 m), ask_pair h, secret_eq h]
    · rw [if_neg m, if_pos m]; rfl
theorem dec_eq (i ct) : t.dec k i ct = dec0 k ρ i ct := by
  unfold HiddenStore.dec dec0 Ring.decaps
  rw [h.cts, h.seeds, List.idxOf?, List.findIdx?_map]
  congr 3; funext c; rw [Bool.eq_iff_iff]; simp
theorem ask_g {w} (ne : w ≠ label "source") (y) : askAt 2 t (.g w y) = pub (.g w y) := by
  have e : (t.opened.find? fun x => w = label "source" ∧ encode [x.1] <+: y) = none := by simp [ne]
  show cells (t.ask (.g w y)) = _
  unfold HiddenStore.ask; simp only [e, h.shown, List.find?_nil]; rfl
theorem askT (f : Fun) : Twins νL νR (Tabs s ρ t) (askL s ρ f) (askAt 2 t f) := by
  cases f with
  | hash y => exact pubT nofun
  | prf key w y =>
    unfold askL askAt; dsimp only
    by_cases e : w = label "pair"
    · subst e; rw [if_pos rfl, if_neg (by simp), ask_pair h]; exact readT _
    · rw [if_neg e, if_pos ⟨by decide, e⟩]; exact pubT fun _ _ q => e (Fun.prf.inj q).2.1
  | g w y =>
    show Twins _ _ _ _ (cells (t.ask (.g w y)))
    unfold askL HiddenStore.ask; dsimp only
    rw [h.opened, List.find?_map, comp_def]; dsimp only
    cases e : s.opened.find? fun x => decide (w = label "source" ∧ encode [x.1] <+: y) with
    | none =>
      simp only [Option.map_none, h.shown, List.find?_nil]; exact pubT nofun
    | some x =>
      obtain rfl : w = label "source" := by have := List.find?_some e; simp only [decide_eq_true_eq] at this; exact this.1
      have m := List.mem_of_find?_eq_some e
      simp only [Option.map_some]
      generalize y.drop (encode [x.1]).length = z
      unfold HiddenStore.own
      by_cases c : z = x.2.2.1
      · have : t.fixed.lookup ((3, x.2.1, label "source", z) : Place) = some (.head x.2.2.2, 0) := by
          rw [h.fixed, c]; have n := h.once.1
          generalize s.opened = l at m n
          induction l with
          | nil => cases m
          | cons a l ih =>
            rw [List.map_cons, List.nodup_cons] at n
            rcases List.mem_cons.1 m with rfl | m
            · simp
            · have : a.2.1 ≠ x.2.1 := fun q => n.1 (q ▸ List.mem_map.2 ⟨x, m, rfl⟩)
              rw [List.map_cons, List.lookup_cons, show (_ == _) = false from by simp [this.symm]]; exact ih m n.2
        rw [this]; simp only [if_pos c, cells_map]; exact (srcT _ _).map _
      · have : t.fixed.lookup ((3, x.2.1, label "source", z) : Place) = none := by
          rw [h.fixed, List.lookup_eq_none_iff]; intro a ma
          obtain ⟨a, ma', rfl⟩ := List.mem_map.1 ma
          by_cases q : x.2.1 = a.2.1
          · obtain rfl := List.inj_on_of_nodup_map h.once.1 m ma' q; simpa using c
          · simp [q]
        rw [this]; simp only [if_neg c]; exact srcT _ _
omit h
theorem prfT (b : Bytes) {w : String} (ne : label w ≠ label "pair") (y : Bytes) :
    Twins νL νR (Tabs s ρ t) (prf0 b w y) (pub (.prf b (label w) y)) := pubT fun _ _ q => ne (Fun.prf.inj q).2.1
theorem pairT (n : ℕ) {w : String} (ne : label w ≠ label "pair") (y : Bytes) :
    Twins νL νR (Tabs s ρ t) (prf0 (s.pairs.getD n []) w y) (pairAt 2 t (t.pairs.getD n (.inr [])) w y) := by
  have r (T T') (u : Tabs s ρ t T T') := getD_rel (a := []) (c := .inr []) u.know.pairs rfl n
  generalize s.pairs.getD n [] = b at *
  generalize t.pairs.getD n (.inr []) = e at *
  cases e with
  | inl c => rw [pairAt_inl]; exact Couples.known_right b (fun T T' u => (r T T' u).2) (prfT _ ne _)
  | inr b' => intro T T' F F' u; obtain rfl : b' = b := r T T' u; rw [pairAt_inr _ _ ne]; exact prfT _ ne _ T T' F F' u
theorem NameVal.known {T' b e} (r : NameVal t.names.length (nameAt t) T' b e) : Known νR (e.elim (nameOf 2 t) pure) b T' := by
  cases e with
  | inl c => exact r.2
  | inr b' => obtain rfl : b' = b := r; exact Known.pure _ _
theorem nameK (n : ℕ) (T T') (u : Tabs s ρ t T T') : Known νR ((t.names.getD n (.inr [])).elim (nameOf 2 t) pure) (s.names.getD n []) T' :=
  (getD_rel (a := []) (c := .inr []) u.know.names rfl n).known
theorem gT (h : Sym s ρ t tr) (n : ℕ) {w : String} (ne : label w ≠ label "source") (y : List Bytes) :
    Twins νL νR (Tabs s ρ t) (g0 w (s.names.getD n [] :: y)) (gAt 2 t (t.names.getD n (.inr [])) w y) :=
  Couples.known_right _ (nameK n) (by rw [ask_g h ne]; exact pubT (f := .g ..) fun _ _ => nofun)
end MoulinHelped.Adaptive.OnBytes.Linking.Name
