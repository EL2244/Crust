import GyreHelped.Links.Proof.Hide.Base
/-! # With unmade MACs skipped, the symbolic service is the ideal one -/
noncomputable section
namespace GyreHelped.Links.Hide
open Classical Finset Function Common Common.Channels Net
open scoped BigOperators ENNReal
variable [Slots] {N : Net} {κ : Capsule Key} {α β : Type}

section Via
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x))
theorem via_eachOf {ι : Type} [Fintype ι] (f : ι → Prog Q R α) : (eachOf f).via g = eachOf fun i => (f i).via g := by
  simp only [eachOf, via_map, via_each]
theorem via_peers (a : N.P) (f : N.P → Prog Q R α) : (peers a f).via g = peers a fun p => (f p).via g := by
  simp only [peers, via_eachOf, via_ite, via_map, via_pure]
end Via
variable (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n))
theorem erase_rd (a : Read N κ) : (rd a).via erase = erase (.inl a) := via_call _ _
theorem erase_link (K r a b n e e' c) : Prog.via (α := Key) erase (rd (.link K r a b n e e' c : Read N κ)) = priv (.link r a b n e e' c) :=
  via_call _ _
theorem erase_pub (x : Raw N κ) (f) : Prog.via (α := x.Out) erase (rd (.pub x f)) = pub x := via_call _ _
theorem erase_pubLink (k r a b e e' c f) : Prog.via (α := Key) erase (rd (.pub (.link k r a b e e' c : Raw N κ) f)) =
    pub (.link k r a b e e' c) := via_call _ _
theorem erase_pubTag (k a b t f) : Prog.via (α := Key) erase (rd (.pub (.tag k a b t : Raw N κ) f)) = pub (.tag k a b t) := via_call _ _
theorem erase_skip (a : Read N κ) : (skip a).via erase = pure () := via_call _ _
theorem erase_enclose (x : Option (N.Link Slots.n)) (e : κ.EK) : (enclose z x e).via erase = Net.enclose z x e := by cases x <;> rfl
theorem erase_keyWith (f r σ a p x mine c) : (keyWith z f r σ a p x mine c).via erase = Net.keyWith z f r σ a p mine c := by
  unfold keyWith Net.keyWith
  simp only [via_ite, via_map, erase_rd]
  rfl
theorem erase_tested (made : Prop) (a : Read N κ) (h : a.Ans = Key) : (tested true made a h).via erase =
    if made then cast h <$> erase (.inl a) else pure 0 := by
  simp only [tested, Bool.true_eq_false, or_false, via_ite, via_map, erase_rd, erase_skip, map_pure]
theorem erase_sym (x : Ask N κ) (hx : ¬ x matches .nonce ..) (b : Book N κ) (l) :
    (fun y => (y.1, y.2.1)) <$> (sym z true x (b, l)).via erase = ideal z x b := by
  cases x with
  | first r a keys =>
    simp only [sym, ideal]
    cases b.ends r a <;> cases N.slot Slots.n (N.enter b.started r) r
    case idle.some =>
      simp only [via_ite, via_bind, via_peers, erase_enclose, via_pure]
      split <;> simp only [map_bind, map_pure]
    all_goals rfl
  | second r a fresh cts =>
    simp only [sym, ideal]
    cases b.ends r a <;> cases N.slot Slots.n b.started r
    case first.some =>
      simp only [via_ite, via_bind, via_peers, erase_enclose, erase_keyWith, erase_link, erase_pubLink, via_pure, map_bind,
        map_pure, freshLink]
    all_goals rfl
  | third r a cts tags =>
    simp only [sym, ideal]
    cases b.ends r a <;> cases N.slot Slots.n b.started r
    case second.some =>
      simp only [via_ite, via_bind, via_peers, erase_keyWith, erase_pubLink, via_pure, via_map, erase_tested, map_bind,
        Bool.true_eq_false, or_false]
      congr 1
      · congr 1; funext p
        split
        · split
          · next h => simp only [h, true_and, Functor.map_map]; rfl
          · next h => simp only [h, false_and, map_pure]
        · rfl
      · funext ok; split <;> simp only [map_bind, map_pure]
    all_goals rfl
  | raw x => simp only [sym, ideal, via_map, erase_rd, Functor.map_map]; rfl
  | use r me p out y =>
    simp only [sym, ideal]
    cases b.ends.key r me p (.inl y) with
    | none => rfl
    | some k =>
      simp only [Option.elim]
      split
      · split <;> simp only [via_map, erase_rd, Functor.map_map] <;> rfl
      · simp only [via_map, via_ite, erase_rd, Functor.map_map]; rfl
  | tag r me p t =>
    simp only [sym, ideal]
    cases b.ends.key r me p (.inr t) with
    | none => rfl
    | some k =>
      simp only [Option.elim]
      split <;> simp only [via_map, erase_rd, Functor.map_map] <;> rfl
  | test r me S t τ =>
    simp only [sym, ideal]
    cases b.ends r me
    case linked =>
      simp only [if_true, via_bind, via_eachOf, via_pure, map_bind, map_pure, Bool.true_eq_false, or_false]
      congr 2; funext p
      simp only [via_ite, via_pure]
      congr 1
      cases b.ends.key r me p (.inr (t p)) with
      | none => rfl
      | some k =>
        simp only [Option.elim, via_ite, erase_tested, erase_pubTag]
        congr 2
    all_goals rfl
  | nonce => simp at hx
theorem full_abs (x : Ask N κ) (u : Inner N κ × Tab₃ N κ) :
    (under (ro Cell.law) (full z true) x u).map (fun r => (r.1, r.2.1.1.1, r.2.2)) =
      under (ro Cell.law) (ideal z) x (u.1.1.1, u.2) := by
  obtain ⟨⟨⟨b, l⟩, h⟩, T⟩ := u
  have e : (under (ro Cell.law) (full z true) x (((b, l), h), T)).map (fun r => (r.1, r.2.1.1.1, r.2.2)) =
      (lawWith (ro Cell.law) ((fun y => (y.1, y.2.1)) <$> (sym z true x (b, l)).via erase) T).map fun r => (r.1.1, r.1.2, r.2) := by
    rw [← serve_noted _ h]
    simp only [under, full, lawWith_map, PMF.map_comp]; rfl
  rw [e]
  by_cases hx : x matches .nonce ..
  · cases x <;> simp at hx
    rename_i r me x
    simp only [sym, ideal, under]
    cases b.ends r me
    case linked =>
      have e (K s n) : Prog.via (α := Digest) erase (rd (.nonce K me s n x : Read N κ)) = priv (.nonce me n) := via_call _ _
      simp only [if_true, via_bind, via_sample, via_map, e, map_bind, Functor.map_map, lawWith_sample_seq, PMF.bind_const]
    all_goals rfl
  · rw [erase_sym z x hx]; rfl
theorem erases : Erases := fun N κ B => by
  rw [Net.chance, Env.pr_eq_mean]
  refine congrArg _ ?_
  refine Eq.trans ?_ (mean_pure (α := Tab₃ N κ) (fun _ => none) _).symm
  refine Eq.trans ?_ (mean_lawWith_sample_seq (h := ro Cell.law) ..).symm
  refine mean_congr _ fun z _ => ?_
  refine Eq.trans ?_ (mean_lawWith_seq (h := ro Cell.law) (φ := fun r : Prop × Tab₃ N κ => ind r.1) ..).symm
  rw [mean_run₃ z true B fun y => ind (y.1 ∨ y.2.1.1.Clash), mean_lawWith_serve, mean_lawWith_serve]
  have := lawWith_abs (fun u : Inner N κ × Tab₃ N κ => (u.1.1.1, u.2)) (full_abs z) (B fun a => (z.keys (none, a)).1)
    (((.empty, []), fun _ => none, []), fun _ => none)
  dsimp only at this
  rw [← this, mean_map]
  simp only [mean_lawWith_pure]
end GyreHelped.Links.Hide
