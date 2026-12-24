import Rime.Reasons.Witness.Names
open Rime.Model Rime.Witness
noncomputable section
namespace Rime.Reasons.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Witness
open Rime.Live hiding p0 e1 e2 e3 e4 sig0 parcel0 in1 in2 in3 in4 m3 st st0 vk0 ev_name ev_step pub0 rec0 group0 held0 got0 keyPlay starts steps recovers stage
open Rime.Live.Sign.M (F)
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row}

section
variable {W : World ρ.n} {l l' : Moves ρ W} {j k : Fin ρ.n}
theorem starter_mono {m : ℕ} (a : Moves ρ W) (h : (starters l)[m]? = some k) : (starters (l ++ a))[m]? = some k := by
  rw [starters, List.filterMap_append]
  exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1).trans h
theorem sent_mono {u} (a : Moves ρ W) (h : SentBy l k u) : SentBy (l ++ a) k u :=
  h.imp (List.mem_append_left _) fun ⟨m, r, b, c⟩ => ⟨m, r, starter_mono a b, List.mem_append_left _ c⟩
theorem brings_mono {y} (a : Moves ρ W) (h : Brings l k y) : Brings (l ++ a) k y := by
  rcases y with _ | _ | ⟨m, _ | _ | _ | _⟩ | _ | _ | _ <;> first | trivial | exact sent_mono a h | skip
  obtain ⟨i, ps, b, c, d⟩ := h
  exact ⟨i, ps, starter_mono a b, sent_mono a c, d⟩
def Pre (j : Fin ρ.n) (l : Moves ρ W) : Prop :=
  ∀ a c b, l = a ++ c :: b → refuses c.1 c.2 = false ∧ ∀ k ∉ W.C, k ≠ j ∨ Signed c.1 → Brings a k c.1
theorem pre_append (h : Pre j l) (h' : ∀ c ∈ l', refuses c.1 c.2 = false ∧ ∀ k ∉ W.C, k ≠ j ∨ Signed c.1 → Brings l k c.1) :
    Pre j (l ++ l') := fun a c b e => by
  rcases List.append_eq_append_iff.1 e with ⟨a', rfl, rfl⟩ | ⟨_ | ⟨d, c'⟩, rfl, v⟩
  · exact (h' c (by simp)).imp_right fun u k n v => brings_mono _ (u k n v)
  · rw [List.append_nil] at h'; exact h' c (by rw [show l' = c :: b from v.symm]; simp)
  · cases (List.cons.inj v).1; exact h _ _ _ rfl
theorem Pre.ok (h : Pre j l) : ∀ c ∈ l, refuses c.1 c.2 = false := fun c m =>
  let ⟨a, b, e⟩ := List.append_of_mem m; (h a c b e).1
end

variable (C : Finset (Fin ρ.n)) (h : Fin ρ.n)
def ids3 (b : Fin ρ.n → Dig) (k : Fin ρ.n) : ThirdEntry (setting ρ (W0 C h)) :=
  { e3 C h (F ρ) k with pairIds := .replicate (above (G := setting ρ (W0 C h)) k).length (b k) }
def in4' (b : Fin ρ.n → Dig) (i : Fin ρ.n) : Run (setting ρ (W0 C h)) := .four 0 0 0 0 0 0 (ids3 C h b) (fun _ => 0) (got0 C h (F ρ) i) (e4 C h (F ρ) i)
def play0 : Moves ρ (W0 C h) := ⟨.name (p0 C h (F ρ)), ()⟩ :: starts C h (F ρ) (Witness.honest C)
def play1 := play0 C h ++ steps C h (F ρ) (fun _ => .one (e1 C h (F ρ))) (fun i => .two (e2 C h (F ρ) i)) (Witness.honest C) 0
def play2 := play1 C h ++ steps C h (F ρ) (fun _ => .two (e2 C h (F ρ))) (m3 C h (F ρ)) (Witness.honest C) 0
def play3 (b : Fin ρ.n → Fin ρ.n → Dig) := play2 C h ++
  steps C h (F ρ) (fun i => .three (ids3 C h (b i)) (parcel0 C h (F ρ) i)) (fun i => .four (e4 C h (F ρ) i)) (Witness.honest C) 0
abbrev staged (a : Fin ρ.n → Run (setting ρ (W0 C h))) := st C h (F ρ) (stage C h (F ρ) fun i => some (a i)) []
variable {C h} (x : Tests) {j k : Fin ρ.n}
theorem three' {b : Fin ρ.n → Dig} {i} (z : b i = 0) : Live.val (τ0 C h) (Model.round x (p0 C h (F ρ)) (toySeed ρ.n i) i (in3 C h (F ρ) i)
    (.three (ids3 C h b) (parcel0 C h (F ρ) i))) = some (.four (e4 C h (F ρ) i), some (in4' C h b i)) := by
  have h₁ : ∀ k, (ids3 C h b k).tags = .replicate (above (G := setting ρ (W0 C h)) k).length 0 := fun _ => rfl
  have me : ids3 C h b i = e3 C h (F ρ) i := by simp [ids3, e3, z]
  simp only [in3, Model.round, Live.val_bind, val_H, val_test, view', val_mapM', Option.bind_some, ite_bind, val_pure]
  rw [if_pos ⟨me, fun j _ => by simp [parcel0], fun j => ⟨by simp [h₁], by simp [Listed, ids3, e3], by unfold ids3 e3; split <;> simp⟩⟩,
    mapM_eq _ _ (fun a => (.replicate (Rime.sent a i).length 0, 0)) fun a ha => by
      simp [h₁, toyTable, toyH, parcel0, headD_one, idx' (mem_below.1 ha), hide_ones, sent_le, headD_zero, FirstEntry.deal, e1]]
  simp [toyTable, toyH, zeroAns, in4', e4, comp_def, map_const_getD]
  split <;> rfl
section
variable (hρ : Rowed ρ)
include hρ
theorem named : Go .all x (st0 C h (F ρ)) [⟨.name (p0 C h (F ρ)), ()⟩] (st C h (F ρ) [] []) :=
  goes_one (ev_name .all x ((hρ.fit C h).few.trans (by decide))) (.nil _)
theorem go0 : Go .all x (st0 C h (F ρ)) (play0 C h) (staged C h (in1 C h (F ρ))) :=
  (named x hρ).append (Witness.goes_starts .all x [] _ fun _ => Witness.mem_honest.1)
theorem go1 : Go .all x (st0 C h (F ρ)) (play1 C h) (staged C h (in2 C h (F ρ))) := (go0 x hρ).append (Witness.goes_stage .all x (Witness.val_one x))
theorem go2 : Go .all x (st0 C h (F ρ)) (play2 C h) (staged C h (in3 C h (F ρ))) :=
  (go1 x hρ).append (Witness.goes_stage .all x (Witness.val_two x (hρ.fit C h)))
theorem go3 {b : Fin ρ.n → Fin ρ.n → Dig} (z : ∀ i, b i i = 0) :
    Go .all x (st0 C h (F ρ)) (play3 C h b) (staged C h fun i => in4' C h (b i) i) :=
  (go2 x hρ).append (Witness.goes_stage .all x fun i => three' x (z i))
end
theorem at_honest (hk : k ∉ C) : (Witness.honest C)[at' C k]? = some k := List.getElem?_idxOf (Witness.mem_honest.2 hk)
theorem staged_at {a} (hk : k ∉ C) : (staged C h a).runs[at' C k]? = some (k, some (a k)) := by
  simp [st, stage, at_honest hk]
theorem mem_steps {r m c} : c ∈ steps C h (F ρ) r m (Witness.honest C) 0 ↔ ∃ i ∉ C, c = ⟨.deliver (at' C i) (r i), some (m i)⟩ := by
  simp only [steps, List.mem_map, Prod.exists, List.mem_zipIdx_iff_getElem?]
  refine ⟨?_, fun ⟨i, n, e⟩ => ⟨i, _, at_honest n, e.symm⟩⟩
  rintro ⟨i, n, e, rfl⟩
  have m := Witness.mem_honest.1 (List.mem_of_getElem? e)
  obtain rfl : n = at' C i := (List.getElem?_inj (List.getElem?_eq_some_iff.1 e).1 ((List.nodup_finRange _).filter _)).1
    (e.trans (at_honest m).symm)
  exact ⟨i, m, rfl⟩
theorem own0 (hk : k ∉ C) : (starters (play0 C h))[at' C k]? = some k := by
  rw [show starters (play0 C h) = Witness.honest C by simp [starters, play0, starts, List.filterMap_map]]
  exact at_honest hk
theorem own1 (hk : k ∉ C) : (starters (play1 C h))[at' C k]? = some k := starter_mono _ (own0 hk)
theorem own2 (hk : k ∉ C) : (starters (play2 C h))[at' C k]? = some k := starter_mono _ (own1 hk)
theorem own3 {b} (hk : k ∉ C) : (starters (play3 C h b))[at' C k]? = some k := starter_mono _ (own2 hk)
theorem sent_step {l r m} (hk : k ∉ C) (o : (starters l)[at' C k]? = some k) : SentBy (l ++ steps C h (F ρ) r m (Witness.honest C) 0) k (m k) :=
  .inr ⟨_, _, starter_mono _ o, List.mem_append_right _ (mem_steps.2 ⟨k, hk, rfl⟩)⟩
theorem sent0 (hk : k ∉ C) : SentBy (play0 C h) k (.one (e1 C h (F ρ) k)) :=
  .inl (List.mem_cons_of_mem _ (List.mem_map.2 ⟨k, Witness.mem_honest.2 hk, rfl⟩))
theorem sent1 (hk : k ∉ C) : SentBy (play1 C h) k (.two (e2 C h (F ρ) k)) := sent_step hk (own0 hk)
theorem sent3 {b} (hk : k ∉ C) : SentBy (play3 C h b) k (.four (e4 C h (F ρ) k)) := sent_step hk (own2 hk)
theorem brings2 {i e parcel} (hk : k ∉ C) (hi : i ∉ C) (a : e k = e3 C h (F ρ) k) (b : parcel k = parcel0 C h (F ρ) i k) :
    Brings (play2 C h) k (.deliver (at' C i) (.three e parcel)) :=
  ⟨i, (above k).map fun j => parcel0 C h (F ρ) j k, own2 hi, by rw [a]; exact sent_step (m := m3 C h (F ρ)) hk (own1 hk), fun l => by
    rw [b, List.getElem?_map, List.getElem?_idxOf (mem_above.2 l)]; rfl⟩
theorem pre0 : Pre j (play0 C h) := by
  refine pre_append (l := []) (fun a _ _ e => by cases a <;> cases e) fun c m => ?_
  rcases List.mem_cons.1 m with rfl | m
  · exact ⟨rfl, fun _ _ _ => trivial⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; exact ⟨rfl, fun _ _ _ => trivial⟩
theorem pre1 : Pre j (play1 C h) := pre_append pre0 fun _ m => by
  obtain ⟨i, -, rfl⟩ := mem_steps.1 m; exact ⟨rfl, fun _ n _ => sent0 n⟩
theorem pre2 : Pre j (play2 C h) := pre_append pre1 fun _ m => by
  obtain ⟨i, -, rfl⟩ := mem_steps.1 m; exact ⟨rfl, fun _ n _ => sent1 n⟩
theorem pre3 {b : Fin ρ.n → Fin ρ.n → Dig} (z : ∀ i, ∀ k ≠ j, b i k = 0) : Pre j (play3 C h b) := pre_append pre2 fun _ m => by
  obtain ⟨i, hi, rfl⟩ := mem_steps.1 m
  exact ⟨rfl, fun k n v => brings2 n hi (by simp [ids3, e3, z i k (v.resolve_right id)]) rfl⟩
theorem pre_key : Pre j (keyPlay C h (F ρ)) := pre_append (pre_append (pre3 fun _ _ _ => rfl) fun _ m => by
    obtain ⟨i, -, rfl⟩ := mem_steps.1 m; exact ⟨rfl, fun _ n _ => sent3 n⟩) fun _ m => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
  exact ⟨rfl, fun k n _ => sent_step (m := fun i => .certification 0 (pub0 C h (F ρ)) (Witness.cert0 C h (F ρ) i)) n (own3 n)⟩
abbrev OneView (l : Moves ρ (W0 C h)) : Prop := ∀ m e u, ⟨.deliver m (.one e), u⟩ ∈ l → e = e1 C h (F ρ)
theorem view_append {l l' : Moves ρ (W0 C h)} (a : OneView l) (b : ∀ m e u, ⟨.deliver m (.one e), u⟩ ∉ l') : OneView (l ++ l') :=
  fun m e u c => (List.mem_append.1 c).elim (a m e u) fun c => (b m e u c).elim
theorem view0 : OneView (play0 C h) := by simp [OneView, play0, starts]
theorem view1 : OneView (play1 C h) := fun m e u c => (List.mem_append.1 c).elim (view0 m e u) fun c => by
  obtain ⟨i, -, c⟩ := mem_steps.1 c; cases c; rfl
theorem view2 : OneView (play2 C h) := view_append view1 (by simp [mem_steps])
theorem view3 {b} : OneView (play3 C h b) := view_append view2 (by simp [mem_steps])
theorem view_key : OneView (keyPlay C h (F ρ)) := view_append (view_append view3 (by simp [mem_steps])) (by simp [recovers])
theorem owners_key : owners (keyPlay C h (F ρ)) = Witness.honest C := by
  simp [owners, keyPlay, starts, steps, recovers, List.filterMap_map]
theorem hears_at (hρ : Rowed ρ) (hh : h ∉ C) {Φ : Face (signer ρ (W0 C h))} {g} (fo : Witness.Follows Φ (τ0 C h) g)
    (rp : Repeats Φ (τ0 C h) g) {t : Tell ρ (W0 C h) (Option Why)} {l a r w} (go : Go .all x (st0 C h (F ρ)) l (staged C h a)) (ok : Pre j l)
    (no : Live.val (τ0 C h) (Model.round x (p0 C h (F ρ)) (toySeed ρ.n h) h (a h) r) = none)
    (only : Keygen.Asks Plain (t.tell (.deliver (at' C h) r) (staged C h a)))
    (e : ev (τ0 C h) (t.tell (.deliver (at' C h) r) (staged C h a)) = some w) : 0 < hears t x Φ l (.deliver (at' C h) r) w :=
  hears_of x fo (path_of x hρ fo rp t go ok.ok (fun ⟨_, m, _⟩ => nomatch m)
    (ev_step .all x (b := []) (staged_at hh) no ▸ ev_mem _ _) rfl (fun _ _ _ good => proper_only good only) e _)
theorem hears_why (hρ : Rowed ρ) (hh : h ∉ C) {Φ : Face (signer ρ (W0 C h))} {g} (fo : Witness.Follows Φ (τ0 C h) g)
    (rp : Repeats Φ (τ0 C h) g) {l a r w} (go : Go .all x (st0 C h (F ρ)) l (staged C h a)) (ok : Pre j l)
    (no : Live.val (τ0 C h) (Model.round x (p0 C h (F ρ)) (toySeed ρ.n h) h (a h) r) = none)
    (e : (Live.val (τ0 C h) (roundKeys h (a h) r)).bind (fun k => Live.val (τ0 C h) (roundWhy (p0 C h (F ρ)) h k (a h) r)) = some w) :
    0 < hears (reasons _) x Φ l (.deliver (at' C h) r) w :=
  hears_at x hρ hh fo rp go ok no (only_deliver (allowed_sizes ρ hρ.listed).1.2.2 (by rintro _ ⟨⟩; simp [p0]) ..)
    ((val_deliver (τ0 C h) (s := staged C h a) rfl (staged_at hh) hh r).trans e)
end Rime.Reasons.Witness
