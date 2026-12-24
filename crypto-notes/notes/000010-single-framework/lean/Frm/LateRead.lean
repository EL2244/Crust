import Frm.LateNet
namespace Frm.Late
open Skel Skel.Prog Skel.Dist Comp Classical
open Frm.Arr (loadAll)
variable {Pt Pb X HX HY σ α : Type} {f : Pt × Nat → Option (Pb × X)}

noncomputable def ra (f : Pt × Nat → Option (Pb × X)) (i : Pt) : List Nat → Cache Pb X → Bool × Cache Pb X
  | [], c => (true, c)
  | g :: l, c => match f (i, g) with | some x => ra f i l (c.keep g x) | none => (false, c)
noncomputable def la (f : Pt × Nat → Option (Pb × X)) (G : List Nat) : List Pt → Cache Pb X → Bool × Cache Pb X
  | [], c => (true, c)
  | i :: l, c => if (ra f i G c).1 then la f G l (ra f i G c).2 else (false, (ra f i G c).2)
section
variable {st : Step σ (Pt × Nat) (Option (Pb × X))} {s : σ} (hf : ∀ q, st s q = .pure (f q, s))
include hf
theorem E_one (c : Cache Pb X) (i g F) : ((read1 c i g).run st s).E F = match f (i, g) with
    | some x => F (((c.keep g x g).map (·.1), c.keep g x), s) | none => F ((none, c), s) := by
  rw [read1, E_ask, hf, E_pure]; cases f (i, g) <;> exact E_ret _ _ _ _
theorem E_ra (i : Pt) : ∀ l (c : Cache Pb X) F, ((readAll i l c).run st s).E F = F (ra f i l c, s)
  | [], _, _ => E_ret _ _ _ _
  | g :: l, c, F => by
    rw [readAll, E_run_bind, E_one hf, ra]
    cases f (i, g) with
    | none => exact E_ret _ _ _ _
    | some x => simp only [Option.isSome_map, keep_some, if_true]; exact E_ra i l _ F
theorem E_la (G : List Nat) : ∀ l (c : Cache Pb X) F, ((loadAll G l c).run st s).E F = F (la f G l c, s)
  | [], _, _ => E_ret _ _ _ _
  | i :: l, c, F => by
    rw [loadAll, E_run_bind, E_ra hf, la]; dsimp only; split
    · exact E_la G l _ F
    · exact E_ret _ _ _ _
end
theorem ra_true {i : Pt} : ∀ {l c c'}, ra f i l c = (true, c') → CExt c c' ∧ ∀ g ∈ l, (f (i, g)).isSome ∧ (c' g).isSome
  | [], _, _, h => by cases h; exact ⟨fun _ _ x => x, nofun⟩
  | g :: l, c, c', h => by
    rw [ra] at h; split at h
    · next x e =>
      obtain ⟨a, b⟩ := ra_true h
      refine ⟨fun g y z => a _ _ (Run.keep_ext c _ x _ _ z), fun g' m => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨by rw [e]; rfl, a.some (keep_some ..)⟩
      · exact b _ m
    · cases h
theorem ra_full {i : Pt} {c : Cache Pb X} : ∀ {l}, (∀ g ∈ l, (f (i, g)).isSome ∧ (c g).isSome) → ra f i l c = (true, c)
  | [], _ => rfl
  | g :: l, h => by
    obtain ⟨a, b⟩ := h g List.mem_cons_self
    obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 a
    rw [ra, e]; dsimp only; rw [Cache.keep, if_pos b]; exact ra_full fun g m => h g (List.mem_cons_of_mem _ m)
theorem la_cons {G i l} {c c1 : Cache Pb X} (h : la f G (i :: l) c = (true, c1)) :
    ∃ c', ra f i G c = (true, c') ∧ la f G l c' = (true, c1) := by
  rw [la] at h; split at h
  · next e => exact ⟨_, Prod.ext e rfl, h⟩
  · cases h
theorem la_true {G} : ∀ {l} {c c1 : Cache Pb X}, la f G l c = (true, c1) → CExt c c1 ∧ ∀ i ∈ l, ∀ g ∈ G, (f (i, g)).isSome
  | [], _, _, h => by cases h; exact ⟨fun _ _ x => x, nofun⟩
  | i :: l, c, c1, h => by
    obtain ⟨c', a, b⟩ := la_cons h
    refine ⟨fun g y z => (la_true b).1 _ _ ((ra_true a).1 _ _ z), fun j m g n => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact ((ra_true a).2 g n).1
    · exact (la_true b).2 j m g n
theorem la_full {G} {c : Cache Pb X} (hc : ∀ g ∈ G, (c g).isSome) : ∀ {l}, (∀ i ∈ l, ∀ g ∈ G, (f (i, g)).isSome) → la f G l c = (true, c)
  | [], _ => rfl
  | i :: l, h => by
    rw [la, ra_full fun g m => ⟨h i List.mem_cons_self g m, hc g m⟩]
    exact la_full hc fun j m => h j (List.mem_cons_of_mem _ m)
theorem pubs_full {c : Cache Pb X} : ∀ {G}, (∀ g ∈ G, (c g).isSome) → ∃ p, pubs c G = some p
  | [], _ => ⟨_, rfl⟩
  | g :: G, h => by
    obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (h g List.mem_cons_self)
    obtain ⟨p, e'⟩ := pubs_full fun g m => h g (List.mem_cons_of_mem _ m)
    exact ⟨x.1 :: p, by simp only [pubs, e, e', Option.bind_some, Option.map_some]⟩
theorem supp_at {uY : List HY} {h : HP HX HY α} : ∀ {τ r}, (h.prog.run (lazy uY) τ).Supp r → At r.2 h r.1 ∧ TExt τ r.2 := by
  induction h with
  | ret a => intro τ r s; obtain rfl := supp_pure s; exact ⟨rfl, fun _ _ x => x⟩
  | ask x k ih =>
    intro τ r s; obtain ⟨y, hy, z⟩ := supp_bind s
    exact ⟨⟨y.1, (ih _ z).2 _ _ (Run.lazy_ext hy).1, (ih _ z).1⟩, fun _ _ w => (ih _ z).2 _ _ ((Run.lazy_ext hy).2 _ _ w)⟩
theorem At.all {τ : Table HX HY} {h : HP HX HY α} {a : α} {p : α → Prop} (x : At τ h a) (y : Std.All p h) : p a := by
  induction h with
  | ret c => cases x; exact y
  | ask q k ih => obtain ⟨u, _, x⟩ := x; exact ih u x (y u)

end Frm.Late
