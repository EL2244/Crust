import Cost.Proof.Circuit.Lay
import Cost.Proof.Paths
/-! # The layout is sound for runs of the machine -/
noncomputable section
namespace Cost.Circuit
open Classical Common Val Cost.Circuit.Shape
open Data (code)
variable {Q' : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] {E : Library} {ρ a g : ℕ} {L : Lent}

/-- Each result of a run is held by the shape that the layout gives. -/
theorem lay_sound (F : L.Fits R' E ρ) : ∀ {c : Code} {t : Shape} {z : Laid} {v : Val}, lay L a g c t = some z → t.Holds v →
    Gives R' E ρ c v (fun _ => True) → Gives R' E ρ c v z.out.Holds := by
  intro c
  induction c with intro t z v h s r
  | id => exact (laid_eq h).1 ▸ s
  | fst => exact (laid_eq h).1 ▸ (part_holds s).1
  | snd => exact (laid_eq h).1 ▸ (part_holds s).2
  | num => exact (laid_eq h).1 ▸ rfl
  | pair c c' ih ih' =>
    obtain ⟨x, y, hx, hy, h⟩ := lay_pair h
    rw [(laid_eq h).1]
    exact gives_pair.2 (((ih hx s ((gives_pair.1 r).mono fun _ _ => trivial)).and (gives_pair.1 r)).mono fun _ p =>
      (ih' hy s p.2).mono fun _ q => both_holds p.1 q)
  | comp c c' ih ih' =>
    obtain ⟨x, y, hx, hy, h⟩ := lay_comp h
    rw [(laid_eq h).1]
    exact gives_comp.2 (((ih' hx s ((gives_comp.1 r).mono fun _ _ => trivial)).and (gives_comp.1 r)).mono fun _ p => ih hy p.1 p.2)
  | ite b c c' ib ih ih' =>
    obtain ⟨k, hk, H⟩ := lay_ite h
    refine gives_ite.2 (((ib hk s ((gives_ite.1 r).mono fun _ _ => trivial)).and (gives_ite.1 r)).mono fun w ⟨p, q⟩ => ?_)
    obtain ⟨_, _, _, x, y, -, hx, hy, h⟩ | ⟨y, e, hy, h⟩ | ⟨x, e, hx, h⟩ := H <;> rw [(laid_eq h).1]
    · split_ifs at q ⊢
      exacts [(ih' hy s q).mono (join_holds ..).2, (ih hx s q).mono (join_holds ..).1]
    · rw [if_pos (e _ p)] at q ⊢; exact ih' hy s q
    · rw [if_neg (e _ p)] at q ⊢; exact ih hx s q
  | op o =>
    obtain ⟨c, ⟨x, y, e, e', h⟩ | h⟩ := lay_op h
    · show z.out.Holds (o.run v.fst v.snd).1
      rw [(laid_eq h).1, value_eq e (sides' c s).1, value_eq e' (sides' c s).2]; rfl
    · exact (wired_good h (sides' c s).1 (sides' c s).2 (sides' c s).1 (sides' c s).2).1
  | ask =>
    obtain ⟨u, e, h⟩ := lay_call h
    rw [(laid_eq h).1]; exact ⟨r.1, fun x q => F.1 _ _ e x (q ▸ s)⟩
  | keep =>
    obtain ⟨u, e, h⟩ := lay_call h
    rw [(laid_eq h).1]; exact F.2 _ _ _ e _ s
  | _ => cases h
end Cost.Circuit
