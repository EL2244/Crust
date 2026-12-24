import MoulinUnaided.Proof.Whole.Committees.VaultPlan
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Pair
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {T : Kinds} {N : Hosts G} (K : Kem) (f : Prf G T) (sk : Host N → Bytes)
  (tab : Slot N → Bytes)

def pick (a : Host N) (c : Bytes) : Option (Slot N) :=
  if h : ∃ s : Slot N, s.1 = a ∧ tab s = c then some h.choose else none
theorem opened_eq {level : ℕ} (hl : 1 ≤ level) (a : Host N) (c : Bytes) (x : Input G T) : opened f level tab a c x =
    (pick tab a c).elim ((f · x) <$> Coin.call (Ora.dec a c)) fun s => Coin.call (Ora.table s x) := by
  unfold opened pick
  by_cases h : ∃ s : Slot N, s.1 = a ∧ tab s = c
  · rw [dif_pos ⟨hl, h⟩, dif_pos h]; rfl
  · rw [dif_neg fun e => h e.2, dif_neg h]; rfl
def Apart : Prop := ∀ s s' : Slot N, s.1 = s'.1 → tab s = tab s' → s = s'
theorem pick_eq (hA : Apart tab) (s : Slot N) : pick tab s.1 (tab s) = some s := by
  have h : ∃ s' : Slot N, s'.1 = s.1 ∧ tab s' = tab s := ⟨s, rfl, rfl⟩
  unfold pick
  rw [dif_pos h, hA _ _ h.choose_spec.1 h.choose_spec.2]
def nameOf (a b : Party G) (L : T.L) (c : Bytes × Bytes) : Known G T := .made (min a b) (max a b) L c
theorem nameOf_comm (a b : Party G) (L : T.L) (c : Bytes × Bytes) : nameOf a b L c = nameOf b a L c := by
  unfold nameOf; rw [min_comm, max_comm]
theorem both_of_minmax {P : Party G → Prop} {a b : Party G} (h1 : P (min a b)) (h2 : P (max a b)) : P a ∧ P b := by
  rcases le_total a b with e | e
  · rw [min_eq_left e] at h1; rw [max_eq_right e] at h2; exact ⟨h1, h2⟩
  · rw [min_eq_right e] at h1; rw [max_eq_left e] at h2; exact ⟨h2, h1⟩
def peer (F : Table N T) (a : Host N) (c : Bytes) (x : Input G T) : Option x.Val :=
  (pick tab a c).elim (some (f (K.dec (sk a) c) x)) fun s => F (.table s x)
def Settled (F : Table N T) (u : Use N) (b : Host N) (L : T.L) (ct : Bytes) (k : Block) : Prop :=
  let c := ctx u.sender u.receiver (tab u.slot) ct
  ∃ x w : Block, F (.table u.slot (.pair u.sender u.receiver L c)) = some x ∧
    peer K f sk tab F b ct (.pair u.receiver u.sender L c) = some w ∧ x + w = k
def valueOf (κ : Known G T → Option Block) (k : Block ⊕ Known G T) : Block := k.elim id fun n => (κ n).getD 0
def nameAt (u : Use N) (L : T.L) (ct : Bytes) : Known G T := nameOf u.receiver u.sender L (ctx u.sender u.receiver (tab u.slot) ct)
structure Rel (v : Vault N T) (F : Table N T) (v' : Vault N T) (F' : Table N T) (κ : Known G T → Option Block) : Prop where
  keys : v.keys = v'.keys.map fun e => (e.1, .inl (valueOf κ e.2))
  drawn : ∀ e ∈ v'.keys, ∀ n, e.2 = .inr n → e.1 = false ∧ (κ n).isSome
  lost : v.lost → v'.lost
  host : v.host = v'.host
  bound : ∀ i j L c, (κ (.made i j L c)).isSome → (v'.host i).isSome ∧ (v'.host j).isSome
  agree : ∀ s x, (∀ a b L c, x = .pair a b L c → a ∈ G.C) → F (.table s x) = F' (.table s x)
  fresh : ∀ s a b L c, a ∉ G.C → κ (nameOf a b L c) = none → F (.table s (.pair a b L c)) = none
  settled : ∀ (u : Use N) b L ct k, v'.host u.receiver = some u.slot.1 → v'.host u.sender = some b →
    κ (nameAt tab u L ct) = some k → Settled K f sk tab F u b L ct k
variable {K f sk tab} {v v' : Vault N T} {F F' : Table N T} {κ : Known G T → Option Block}
theorem rel_init : Rel K f sk tab Vault.empty (fun _ => none) Vault.empty (fun _ => none) fun _ => none :=
  ⟨rfl, by simp [Vault.empty], id, rfl, fun _ _ _ _ h => by simp at h, fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ h => by simp at h⟩
theorem Rel.length (h : Rel K f sk tab v F v' F' κ) : v.keys.length = v'.keys.length := by rw [h.keys, List.length_map]
theorem Rel.key (h : Rel K f sk tab v F v' F' κ) (i : ℕ) : v.key i = .inl (valueOf κ (v'.key i)) := by
  unfold Vault.key
  rw [h.keys, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases v'.keys[i]? <;> rfl
theorem Rel.has (h : Rel K f sk tab v F v' F' κ) {i : ℕ} {n} (e : v'.key i = .inr n) : (κ n).isSome := by
  unfold Vault.key at e
  rw [List.getD_eq_getElem?_getD] at e
  cases hi : v'.keys[i]? with
  | none => rw [hi] at e; cases e
  | some y => rw [hi] at e; exact (h.drawn y (List.mem_of_getElem? hi) n e).2
theorem Rel.bound' (h : Rel K f sk tab v F v' F' κ) {a b : Party G} {L : T.L} {c : Bytes × Bytes} (hk : (κ (nameOf a b L c)).isSome) :
    (v'.host a).isSome ∧ (v'.host b).isSome :=
  both_of_minmax (P := fun x => (v'.host x).isSome) (h.bound _ _ L c hk).1 (h.bound _ _ L c hk).2
theorem Rel.flag (h : Rel K f sk tab v F v' F' κ) {p p' : Prop} (hp : p → p') : Rel K f sk tab (v.flag p).2 F (v'.flag p').2 F' κ :=
  by
  refine { h with lost := fun e => ?_ }
  simp only [Vault.flag, Bool.or_eq_true, decide_eq_true_eq] at e ⊢; exact e.imp h.lost hp
theorem Rel.add (h : Rel K f sk tab v F v' F' κ) (b : Bool) (k : Block) :
    Rel K f sk tab (v.add b (.inl k)).2 F (v'.add b (.inl k)).2 F' κ :=
  { h with
    keys := by simp only [Vault.add, List.map_append, h.keys]; rfl
    drawn := fun e he n hn => by
      obtain he | he := List.mem_append.1 he
      · exact h.drawn e he n hn
      · rw [List.mem_singleton.1 he] at hn; cases hn }
theorem Rel.name (h : Rel K f sk tab v F v' F' κ) {n k} (hn : κ n = some k) :
    Rel K f sk tab (v.add false (.inl k)).2 F (v'.add false (.inr n)).2 F' κ :=
  { h with
    keys := by simp only [Vault.add, List.map_append, h.keys, List.map_singleton, valueOf, Sum.elim_inr, hn, Option.getD_some]
    drawn := fun e he n' hn' => by
      obtain he | he := List.mem_append.1 he
      · exact h.drawn e he n' hn'
      · rw [List.mem_singleton.1 he] at hn' ⊢; cases hn'; exact ⟨rfl, by rw [hn]; rfl⟩ }
theorem host_or (w g : Party G → Option (Host N)) {x : Party G} (hx : (w x).isSome) : (w x).or (g x) = w x := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hx; rw [hy]; rfl
theorem Rel.bind (h : Rel K f sk tab v F v' F' κ) (g : Party G → Option (Host N)) :
    Rel K f sk tab { v with host := fun j => (v.host j).or (g j) } F { v' with host := fun j => (v'.host j).or (g j) } F' κ :=
  { h with
    host := by rw [h.host]
    bound := fun i i' L c hk => by
      have hb := h.bound i i' L c hk
      exact ⟨by show ((v'.host i).or (g i)).isSome; rw [host_or _ g hb.1]; exact hb.1,
        by show ((v'.host i').or (g i')).isSome; rw [host_or _ g hb.2]; exact hb.2⟩
    settled := fun u b L ct k hr hs hk => by
      have hb := h.bound' (by rw [show nameOf _ _ _ _ = nameAt tab u L ct from rfl, hk]; rfl)
      change (v'.host u.receiver).or (g u.receiver) = _ at hr
      change (v'.host u.sender).or (g u.sender) = _ at hs
      rw [host_or _ g hb.1] at hr
      rw [host_or _ g hb.2] at hs
      exact h.settled u b L ct k hr hs hk }
theorem Rel.keys_update (h : Rel K f sk tab v F v' F' κ) {n} (hn : κ n = none) (k : Block) :
    v.keys = v'.keys.map fun e => (e.1, .inl (valueOf (update κ n (some k)) e.2)) := by
  rw [h.keys]
  refine List.map_congr_left fun e he => ?_
  obtain ⟨b, e | n'⟩ := e
  · rfl
  · have : n' ≠ n := fun e' => by simpa [e', hn] using (h.drawn _ he n' rfl).2
    simp only [valueOf, Sum.elim_inr, update_of_ne this]
theorem Rel.drawn_update (h : Rel K f sk tab v F v' F' κ) (n) (k : Block) :
    ∀ e ∈ v'.keys, ∀ n', e.2 = .inr n' → e.1 = false ∧ (update κ n (some k) n').isSome := fun e he n' hn' =>
  ⟨(h.drawn e he n' hn').1, by
    by_cases e' : n' = n
    · rw [e', update_self]; rfl
    · rw [update_of_ne e']; exact (h.drawn e he n' hn').2⟩
theorem Rel.both (h : Rel K f sk tab v F v' F' κ) (s : Slot N) {x : Input G T} (hx : ∀ a b L c, x = .pair a b L c → a ∈ G.C)
    (w : x.Val) : Rel K f sk tab v (update F (.table s x) (some w)) v' (update F' (.table s x) (some w)) κ := by
  have keep (s' a b L c) (ha : a ∉ G.C) :
      update F (.table s x) (some w) (.table s' (.pair a b L c)) = F (.table s' (.pair a b L c)) :=
    update_of_ne (fun e => by cases e; exact ha (hx _ _ _ _ rfl)) _ _
  refine { h with
    agree := fun s' x' hx' => ?_
    fresh := fun s' a b L c ha hκ => ?_
    settled := fun u b L ct k hr hb hκ => ?_ }
  · by_cases e : (Ora.table s' x' : Ora N T) = .table s x
    · cases e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne e]; exact h.agree s' x' hx'
  · rw [keep _ _ _ _ _ ha]; exact h.fresh s' a b L c ha hκ
  · obtain ⟨x₁, w', h1, h2, h3⟩ := h.settled u b L ct k hr hb hκ
    refine ⟨x₁, w', (keep _ _ _ _ _ u.honest.1).trans h1, Eq.trans ?_ h2, h3⟩
    unfold peer
    cases pick tab b ct with
    | none => rfl
    | some s'' => exact keep _ _ _ _ _ u.honest.2.1
theorem use_ext {u u' : Use N} (h1 : u.slot = u'.slot) (h2 : u.sender = u'.sender) (h3 : u.receiver = u'.receiver) :
    u = u' := by
  obtain ⟨s, a, b, _⟩ := u
  obtain ⟨s', a', b', _⟩ := u'
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  rfl
theorem same_name (hA : Apart tab) {w : Party G → Option (Host N)} {u u' : Use N} {L L' : T.L} {ct ct' : Bytes}
    (hu : w u.receiver = some u.slot.1) (hu' : w u'.receiver = some u'.slot.1) (e : nameAt tab u' L' ct' = nameAt tab u L ct) :
    L' = L ∧ (u' = u ∧ ct' = ct ∨ u'.sender = u.receiver ∧ u'.receiver = u.sender ∧ tab u'.slot = ct ∧ ct' = tab u.slot) := by
  have hne : u.sender ≠ u.receiver := u.honest.2.2
  simp only [nameAt, nameOf, Known.made.injEq] at e
  obtain ⟨h1, h2, h3, h4⟩ := e
  refine ⟨h3, ?_⟩
  have hs : u'.sender = u.sender ∧ u'.receiver = u.receiver ∨ u'.sender = u.receiver ∧ u'.receiver = u.sender := by
    simp only [min_def, max_def] at h1 h2
    split_ifs at h1 h2 <;> simp [h1, h2]
  unfold ctx at h4
  obtain ⟨e1, e2⟩ | ⟨e1, e2⟩ := hs
  · have hw : w u'.receiver = some u.slot.1 := by rw [e2]; exact hu
    have hh : u'.slot.1 = u.slot.1 := Option.some.inj (hu'.symm.trans hw)
    clear hu hu' hw
    rw [e1, e2] at h4
    have : tab u'.slot = tab u.slot ∧ ct' = ct := by split_ifs at h4 <;> simp_all
    exact .inl ⟨use_ext (hA _ _ hh this.1) e1 e2, this.2⟩
  · rw [e1, e2] at h4
    refine .inr ⟨e1, e2, ?_⟩
    split_ifs at h4 with a b b
    · exact absurd a (not_lt.2 b.le)
    · simp_all
    · simp_all
    · exact absurd (le_antisymm (not_lt.1 a) (not_lt.1 b)) hne
theorem ctx_swap {j i : Party G} (h : j ≠ i) (a b : Bytes) : ctx i j b a = ctx j i a b := by
  unfold ctx
  split_ifs with x y y
  · exact absurd x (not_lt.2 y.le)
  · rfl
  · rfl
  · exact absurd (le_antisymm (not_lt.1 x) (not_lt.1 y)) h
theorem Rel.make (h : Rel K f sk tab v F v' F' κ) (hA : Apart tab) {u : Use N} {b : Host N} {L : T.L} {ct : Bytes} {k : Block}
    {F₁ : Table N T} (hr : v'.host u.receiver = some u.slot.1) (hb : v'.host u.sender = some b)
    (hn : κ (nameAt tab u L ct) = none)
    (off : ∀ s' x, x ≠ .pair u.sender u.receiver L (ctx u.sender u.receiver (tab u.slot) ct) →
      x ≠ .pair u.receiver u.sender L (ctx u.sender u.receiver (tab u.slot) ct) → F₁ (.table s' x) = F (.table s' x))
    (hs : Settled K f sk tab F₁ u b L ct k) :
    Rel K f sk tab v F₁ v' F' (update κ (nameAt tab u L ct) (some k)) := by
  have keep (s' a b' L' c) (e : nameOf a b' L' c ≠ nameAt tab u L ct) :
      F₁ (.table s' (.pair a b' L' c)) = F (.table s' (.pair a b' L' c)) :=
    off _ _ (fun e' => by cases e'; exact e (nameOf_comm ..)) fun e' => by cases e'; exact e rfl
  refine ⟨h.keys_update hn k, h.drawn_update _ k, h.lost, h.host, fun i j L' c hk => ?_,
    fun s' x hx => ?_, fun s' a b' L' c ha hκ => ?_, fun u' b' L' ct' k' hr' hb' hκ => ?_⟩
  · by_cases e : (Known.made i j L' c : Known G T) = nameAt tab u L ct
    · have hh : (v'.host u.receiver).isSome ∧ (v'.host u.sender).isSome := ⟨by rw [hr]; rfl, by rw [hb]; rfl⟩
      simp only [nameAt, nameOf, Known.made.injEq] at e
      obtain ⟨rfl, rfl, -, -⟩ := e
      exact ⟨by rcases min_choice u.receiver u.sender with e | e <;> rw [e] <;> first | exact hh.1 | exact hh.2,
        by rcases max_choice u.receiver u.sender with e | e <;> rw [e] <;> first | exact hh.1 | exact hh.2⟩
    · rw [update_of_ne e] at hk; exact h.bound i j L' c hk
  · exact (off s' x (fun e => u.honest.1 (hx _ _ _ _ e)) fun e => u.honest.2.1 (hx _ _ _ _ e)).trans (h.agree s' x hx)
  · have e : nameOf a b' L' c ≠ nameAt tab u L ct := fun e => by rw [e, update_self] at hκ; cases hκ
    rw [update_of_ne e] at hκ
    exact (keep _ _ _ _ _ e).trans (h.fresh s' a b' L' c ha hκ)
  · by_cases e : nameAt tab u' L' ct' = nameAt tab u L ct
    · rw [e, update_self] at hκ
      obtain rfl : k = k' := Option.some.inj hκ
      obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨e1, e2, rfl, rfl⟩⟩ := same_name hA hr hr' e
      · obtain rfl : b' = b := Option.some.inj (hb'.symm.trans hb)
        exact hs
      · obtain ⟨x₁, w, h1, h2, h3⟩ := hs
        have eb : b = u'.slot.1 := Option.some.inj (hb.symm.trans (by rw [← e2]; exact hr'))
        have eb' : b' = u.slot.1 := Option.some.inj (hb'.symm.trans (by rw [e1]; exact hr))
        subst eb eb'
        have p1 : pick tab u'.slot.1 (tab u'.slot) = some u'.slot := pick_eq tab hA u'.slot
        have p2 : pick tab u.slot.1 (tab u.slot) = some u.slot := pick_eq tab hA u.slot
        unfold peer at h2
        rw [p1] at h2
        refine ⟨w, x₁, ?_, ?_, (add_comm _ _).trans h3⟩
        · rw [e1, e2, ctx_swap (show u.sender ≠ u.receiver from u.honest.2.2)]; exact h2
        · unfold peer
          rw [p2, e1, e2, ctx_swap (show u.sender ≠ u.receiver from u.honest.2.2)]; exact h1
    · rw [update_of_ne e] at hκ
      obtain ⟨x₁, w, h1, h2, h3⟩ := h.settled u' b' L' ct' k' hr' hb' hκ
      refine ⟨x₁, w, (keep _ _ _ _ _ (by rw [nameOf_comm]; exact e)).trans h1, Eq.trans ?_ h2, h3⟩
      unfold peer
      cases pick tab b' ct' with
      | none => rfl
      | some s'' => exact keep _ _ _ _ _ e
end MoulinUnaided.Whole.Pairwise.OnHosts.Pair
