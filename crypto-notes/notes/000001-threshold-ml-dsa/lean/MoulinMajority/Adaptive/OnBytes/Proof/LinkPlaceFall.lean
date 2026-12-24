import MoulinMajority.Adaptive.OnBytes.Proof.LinkPlaceFallSafe
import MoulinMajority.Adaptive.OnBytes.Proof.LinkPlaceFallCover
import MoulinMajority.Adaptive.OnBytes.Proof.LinkPlaceFallStated
import MoulinMajority.Adaptive.OnBytes.Proof.LinkPlaceEasy
/-! # The fall of a host -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open Common.Hop (leaves_bind leaves_map leaves_true)
variable {G : Setup} {k : Kit G} {g : Fixed} {W : Watch G} {z : Stand G} {s s₁ : HiddenStore G} {h : Party G} {P : List (Party G)}
  {links : List (Link G)}

theorem keys_ext {E E' Fx : List (Place × Stated × ℕ)} (e : E.map (·.1) = E'.map (·.1)) (a : ∀ p ∈ E, Fx.lookup p.1 = some p.2)
    (a' : ∀ p ∈ E', Fx.lookup p.1 = some p.2) : E = E' := by
  induction E generalizing E' with
  | nil => exact (List.map_eq_nil_iff.1 e.symm).symm
  | cons p E ih =>
    obtain _ | ⟨p', E'⟩ := E'
    · cases e
    simp only [List.map_cons, List.cons.injEq] at e
    have : p = p' := Prod.ext e.1 (Option.some.inj ((a p (by simp)).symm.trans (e.1 ▸ a' p' (by simp))))
    rw [this, ih e.2 (fun q m => a q (by simp [m])) fun q m => a' q (by simp [m])]
theorem Owns.mono {F F' : Finset (Party G)} {L x e} (o : Owns F' s L x e) (sub : F ⊆ F') : Owns F s L x e :=
  let ⟨y, hy, j, m, pl, q⟩ := o; ⟨y, hy, j, m, Placed.mono pl sub, q⟩
theorem Pend.mono {F F' : Finset (Party G)} {x} (o : Pend F' W x) (sub : F ⊆ F') : Pend F W x :=
  o.imp (fun ⟨e, l, a, n, b⟩ => ⟨e, l, a, fun m => n (sub m), b⟩) fun ⟨w, m, r, ⟨y, hy, a, n⟩, b⟩ => ⟨w, m, r, ⟨y, hy, a, fun m => n (sub m)⟩, b⟩
theorem inv_fall (i : Inv W z s) {y y'} (pl : W.Places z s (.fall h P z.fallen links) y') (o : FallOut s h s₁) :
    Inv (W.note z s (.fall h P z.fallen links) y) (fell P z) s₁ := by
  obtain ⟨ps, ns, md, ⟨H, fx, -⟩, dis, sp, sk⟩ := o
  obtain ⟨kz, fz⟩ := fell_kept P z
  have sub : z.fallen ⊆ (fell P z).fallen := fz ▸ subset_union_left
  have gr (x y) (e : s.fixed.lookup x = some y) : s₁.fixed.lookup x = some y := by rw [fx, List.lookup_append, e]; rfl
  have i₁ : Inv W { fell P z with falls := z.falls } { s₁ with disclosed := s.disclosed, shownPairs := s.shownPairs, shownKems := s.shownKems } :=
    i.pass ⟨rfl, rfl, rfl, rfl⟩ kz rfl (by rw [show HiddenStore.pairs _ = s₁.pairs from rfl, ps]) (by rw [show HiddenStore.names _ = s₁.names from rfl, ns]) gr
      (by have := i.counted; unfold Counted at this ⊢; simp only [ns, md]; exact this) (fun _ => .inl) (List.Subset.refl _) (fun _ => .inl) ⟨rfl, rfl⟩
  refine ⟨i₁.seated, i₁.counted, i₁.seeded, Pairs.fall (F := z.fallen) i₁.pairs sub, i₁.range, i₁.seeds, fun c m => ?_, i₁.named, i₁.dith,
    fun x e o => i₁.owned x e (Owns.mono (F := z.fallen) o sub), fun c m => ?_, fun y hy n c m => ?_, i₁.wides⟩
  · rcases dis c m with m | m
    · exact (i₁.shown c m).imp_left fun q => Set.mem_union_left _ q
    · exact .inl (Set.mem_union_right _ m)
  · rw [sk, List.mem_append]; exact (sp c m).imp_left (i.sub c)
  · rintro (q | q)
    · exact i.quiet y hy (fun w => n (sub w)) c m q
    · exact ((pl.2.2 y hy).2 (fz ▸ n) c q).1 m
theorem core_fall {s' μ} (i : Inv W z s) (c : CoreAt W z.fallen s (s, s', μ)) {y y'} (pl : W.Places z s (.fall h P z.fallen links) y')
    (st : W.Steps z (.fall h P z.fallen links)) (o : FallOut s h s₁) {T} (m : T ∈ μ.support) :
    CoreAt (W.note z s (.fall h P z.fallen links) y) (fell P z).fallen s₁
      (s₁, { s₁ with fixed := s'.fixed ++ told s z.fallen links (rowed T (helds P z)) ++ s₁.fixed.drop s.fixed.length }, μ) := by
  obtain ⟨ps, ns, -, ⟨H, fx, hd⟩, dis, sp, -⟩ := o
  have stb : Stable s s₁ W.firsts := .of_eq ps ns
  have sub : z.fallen ⊆ z.fallen ∪ P.toFinset := subset_union_left
  have ky : (rowed T (helds P z)).map (·.1) = P := by rw [rowed, List.map_map]; exact helds_keys P z
  rw [(fell_kept P z).2, show s₁.fixed.drop s.fixed.length = H by rw [fx, List.drop_left]]
  show Core _ (W.firsts.map (·.2.1)) (Owns _ s₁ W.firsts) (fun x => Pts s₁ W.firsts x ∨ Samp W x) (Pend _ W) _
  rw [stb.owns, stb.pts]
  refine Core.fall c sub (told_agrees i c pl st m) fx hd (fun _ _ o => o.mono sub) (fun _ o => o.mono sub) ?_ fun x o n => ?_
  · rintro x e ⟨y, hy, j, mj, p, d, q⟩ a b
    refine ⟨y, hy, j, mj, ⟨p.1, ?_⟩, d, q⟩
    rcases d with ⟨u, v⟩ | ⟨u, v⟩
    exacts [⟨v ▸ b, u ▸ a⟩, ⟨u ▸ a, v ▸ b⟩]
  · refine (told_covers i pl st ky o).imp_right fun ⟨a, b, q⟩ => ⟨?_, q⟩
    rintro (⟨u, v⟩ | ⟨u, v⟩)
    exacts [(dis _ v).elim (fun w => n (.inl ⟨u, w⟩)) (a u), (sp _ v).elim (fun w => n (.inr ⟨u, w⟩)) (b u)]
theorem goal_fall (_ : G.Ok) (h P F links) : Goal k g (.fall h P F links) := fun W z s s' μ lg i c Φ Φ' h0 hF => by
  by_cases fine : W.Places z s (.fall h P F links) (⟨0, [], [], []⟩, []) ∧ W.Steps z (.fall h P F links)
  swap; · exact rl_zero _ _ fun r => h0 r.1 r.2 fine
  obtain ⟨pl, st⟩ := fine
  obtain rfl : F = z.fallen := st.1
  have mays := mays_of st.2.1 st.2.2.1 st.2.2.2.1
  obtain ⟨T₀, m₀⟩ := μ.support_nonempty
  have ky (T) : (rowed T (helds P z)).map (·.1) = P := by rw [rowed, List.map_map]; exact helds_keys P z
  have one {T} (m : T ∈ μ.support) : told s z.fallen links (rowed T (helds P z)) = told s z.fallen links (rowed T₀ (helds P z)) :=
    keys_ext (told_keys ((ky T).trans (ky T₀).symm)) (told_agrees i c pl st m) (told_agrees i c pl st m₀)
  let out := (helds P z).map fun y => (y.1, y.2.online, y.2.stored)
  have left : rl k g (Vault.answer false (.fall h P z.fallen links)) (z, s, lg) Φ =
      avg (fixed (gc g) (s.fall h [] [])) fun r => Φ ((r.1, out), fell P z, r.2, lg) := by
    simp only [Vault.answer, rl_bind]
    erw [rl_falls mays, rl_map, rl_safely]
    rfl
  have right (T) : rr k g (.fall h P z.fallen links) (Vault.answer true (.fall h P z.fallen links)) (z, s', T) Φ' =
      avg (fixed (gc g) (s.fall h [] [])) fun r => Φ' ((r.1, out), fell P z,
        { r.2 with fixed := s'.fixed ++ told s z.fallen links (rowed T (helds P z)) ++ r.2.fixed.drop s.fixed.length }, T) := by
    simp only [Vault.answer, rr_bind]
    erw [rr_falls mays, rr_map, rr_safely]
    have same : s' = { s with fixed := s'.fixed } := c.same
    have o : (rowed T (helds P z)).map (fun y => (y.1, y.2.online, y.2.stored)) = out := by rw [rowed, List.map_map]; rfl
    simp only [HiddenStore.answer, o, if_true]
    rw [same, fall_fixed, fixed_map, avg_map]
    rfl
  rw [left, funext right]
  rw [avg_comm]
  refine avg_le_avg fun r m => ?_
  have o := leaves_fixed _ (fall_out s h) r m
  refine (hF (r.1, out) _ (r.2, _, μ) lg (inv_fall i pl o) (core_fall i c pl st o m₀)).trans (avg_le_avg fun T m => ?_)
  rw [one m]
end MoulinMajority.Adaptive.OnBytes.Linking.Place
