import MoulinMajority.Sealed.Identify.Witness.RunEarly
/-! # The batch up to its load -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map)
open MoulinMajority.Sealed.Seen hiding Round Early Late Ready Wave
open MoulinMajority.Sessions (types Mac share)
open MoulinMajority.Witness (L V D own' batchQ nextBody)
open Shared.Games Moulin.Proof
variable {G : Setup} {V' : Type} {F : Form G V'} {o : Tables G} {a : Answer G} {z : Request (types G V')} {H : Held G} {σ : Bool} {c c' : Config (layered F)}
  {K : Party G × Party G → Dig} {st : Party G → Store G} {dec : Bytes → Inner G} {key : KeyInfo} {n₀ : ℕ} {T : Table G} {r : ℕ → Broadcast G} {N n : ℕ} {β₀ : Bind}
  {h : Record G} {w : Party G → Word G} {x : Party G → Input G V'} {i : Party G} {pub : (types G V').Pub} {t : Task G}

/-- A start on a process that exists is refused. -/
theorem refused {ar b} (u : At c st ar t b) (t' : Task G) (s : Source) : ∃ c', ran o (each G.n fun j => Sealed.tell F j 0 (.inr (.start 0 t' s))) c = (fun _ => .nothing, c') ∧
    c'.log.pub = c.log.pub ∧ At c' st ar t b := by
  obtain ⟨c', e, p, ev, st', -⟩ := ran_tells o id injective_id 0 (fun _ => .inr (.start 0 t' s)) id c u.clean nofun
  have q (i) : stepAt o c i (.inr (.start 0 t' s)) = ((.nothing, none), (c.state i).2) := by
    simp only [stepAt, Desk.step, (u.state i).2.2, reduceCtorEq, false_and, if_false, eval_pure]
  simp only [id, q, id_map] at e ev st'
  have mem {y} (m : y ∈ c'.log.events) : (∃ j, y = .step j 0 (.inr (.start 0 t' s)) (.nothing, none) []) ∨ y ∈ c.log.events := by
    rw [ev, List.mem_append, List.mem_reverse, List.mem_ofFn] at m
    exact m.imp_left fun ⟨j, u⟩ => ⟨j, u.symm⟩
  refine ⟨c', e, p, fun i m => (mem m).elim nofun (u.clean i), fun i => by rw [st']; exact u.state i,
    fun v i run y ⟨_, _, m⟩ => (mem m).elim nofun fun m => u.quiet v i run y ⟨_, _, m⟩,
    fun _ _ _ _ _ _ _ _ m => (mem m).elim nofun (u.marks _ _ _ _ _ _ _ _), fun j hj rid => ?_,
    fun _ _ _ _ _ m => (mem m).elim (fun ⟨_, u⟩ => by cases u; exact ⟨rfl, nofun⟩) (u.mute _ _ _ _ _)⟩
  rw [ages_round c.log c'.log 0 _ _ ev]; exact u.line j hj rid
theorem deal_shape (hb : ∀ x y i c, o (.inr (.bindSeed x y i c)) = β₀) {p : Proc G} {s l u v b x x' p'}
    (e : eval (wants o i s) (p.begin i F l u v) = some (.deal b x x', p')) : x = (places p.t i).map (fun _ => β₀) ∧ x'.length = (partners p.t i).length := by
  unfold Proc.begin at e
  rw [eval_bind] at e
  split_ifs at e
  · cases e
  simp only [eval_bind, eval_pure, Seen.eval_mapM] at e
  split at e <;> cases e
  exact ⟨List.map_congr_left fun c _ => hb .., List.length_map _⟩
theorem first_round (f : Fair F o K st dec key n₀ T r N) (hb : ∀ x y i c, o (.inr (.bindSeed x y i c)) = β₀) (pub) : let t := whole G key n₀
    let u j := (Seen.fresh o st t j).nonce; let y : Dig := o (.inr (.hash (.part 0 0 none)))
    ∃ c w c', ran o (each G.n fun j => Sealed.tell F j 0 (.inr (.start 0 t (0, 0)))) ⟨⟨pub, []⟩, fun i => (st i, {}), ()⟩ = (fun j => .nonce (u j), c) ∧
      ran o (toAll F 0 fun _ => .first u fun _ => y) c = (w, c') ∧
      Before o K st dec key n₀ T r 1 pub c' (o (.inr (.hash (.view (o (.inr (.hash (.rid t u)))) {} fun _ => y))), w) ∧
      ∀ j, ∃ v, w j = .deal (Seen.bodies G key n₀ T r 1 j) ((places t j).map fun _ => β₀) v ∧ v.length = (partners t j).length := by
  intro t u y
  obtain ⟨c, e, p, at', -⟩ := greet_ran (D := F) (o := o) (pub := pub) f.admits
  obtain ⟨c₁, e₁, -⟩ := ran_tells o id injective_id 0 (fun _ => .inr (.start 0 t (0, 0))) id ⟨⟨pub, []⟩, fun i => (st i, {}), ()⟩ nofun nofun
  have s (i) : (stepAt (D := F) o ⟨⟨pub, []⟩, fun i => (st i, {}), ()⟩ i (.inr (.start 0 t (0, 0)))).1.1 = .nonce (u i) := by
    simp only [stepAt, Desk.step, t, f.admits i, and_self, if_true, eval_map, ev_nonce]; rfl
  simp only [id, id_map] at e₁
  rw [funext s] at e₁
  obtain rfl : c₁ = c := by
    unfold greet at e
    rw [each_map, bind_map_left, ran_then o e₁] at e
    exact congrArg Prod.snd e
  choose k ek using fun j => Witness.after_one t T none' r j rfl
  choose x x' eb using fun j => eval_begin (D := F) (o := o) rfl (f.admits j) f.streams rfl (ek j)
  obtain ⟨c', e', p', at''⟩ := at'.toAll o (fun _ => .first _ _) _ _ (fun i => (take_first (by rfl) (by rfl)).trans (eb i))
    fun i => ⟨rfl, one_ne_zero⟩
  have bd (j) : Seen.bodies G key n₀ T r 1 j = { deal := fun b => t.plan.entry t j ⟨fun k => (T j k, T k j), 0, 0⟩ b } := by
    simp only [Seen.bodies, nextBody]; rw [show Witness.after (whole G key n₀) j _ = _ from ek j]; rfl
  refine ⟨_, _, c', e₁, e', ⟨p'.trans p, _, _, ⟨at'', fun j => ⟨⟨rfl, rfl, rfl, rfl, rfl, one_ne_zero⟩, _, _, k j, rfl, rfl, rfl, rfl, rfl, rfl, ek j, rfl, rfl⟩⟩,
    fun j => (if_pos rfl).mpr ⟨⟨x j, x' j, by rw [bd]; rfl⟩, if_neg (by simp only [echoes, Seen.echoOf]; rw [show Witness.after (whole G key n₀) j _ = _ from ek j]; exact notMem_empty _)⟩⟩,
    fun j => ⟨x' j, by rw [bd, (deal_shape hb (eb j)).1]; rfl, (deal_shape hb (eb j)).2⟩⟩
attribute [local irreducible] Goes Plan.engine
/-- From any round before the commit point up to it. -/
theorem early_all (hm : a.mute = ∅) (f : Fair F o K st dec key n₀ T r (N + 1)) (J : Judge o key n₀ T r β₀) {κ : PrepResult G}
    (done : ∀ j, Witness.after (whole G key n₀) j (L (whole G key n₀) T none' r (N + 1)) = .done κ) {u q₀}
    (hu : ∀ j, u j = update (κ.out j (own' (whole G key n₀) T none' j) + Pi.single .pad (padOver j univ (own' (whole G key n₀) T none' j).streams .online)) .key
      ((share (st j).1 (whole G key n₀) j).getD 0)) (hq : ∀ j, q₀ j = batchQ (whole G key n₀) key (D (whole G key n₀) T none' r (N + 1)) κ.revealed j) :
    ∀ (k n : ℕ) {c' : Config (layered F)} {th w}, n + k = N → n ≠ 0 → Before o K st dec key n₀ T r n pub c' (th, w) →
      ∃ cN xf cf, After o K st dec key n₀ u q₀ 0 (N + 1) pub cf xf ∧ ∀ c (h : Record G) x H, h.th = th → Noted key n₀ T r β₀ n h → ran o (toAll F 0 x) c = (w, c') →
      (n = 1 → ∀ j, ∃ v, w j = .deal (Seen.bodies G key n₀ T r 1 j) ((places (whole G key n₀) j).map fun _ => β₀) v ∧ v.length = (partners (whole G key n₀) j).length) →
      ∃ res, (∃ h₂ x₂, res = .inr (κ, h₂, x₂) ∧ Noted key n₀ T r β₀ (N + 1) h₂ ∧ h₂.th = xf.1 ∧ ran o (toAll F 0 x₂) cN = (xf.2, cf)) ∧
        Ends o a z (early (fun _ _ _ m => some (dec m)) (whole G key n₀) key (fun _ => 0) (Witness.after (whole G key n₀) i (L (whole G key n₀) T none' r n)) h x) H σ c res σ cN
  | 0, n, c', th, w, e, h0, b => by
    obtain rfl : n = N := e
    obtain ⟨x', c'', e', af⟩ := commit_round (κ := fun _ => κ) f h0 done hu hq b
    obtain ⟨s, k, fl, -⟩ := f.calm.fly n (by omega) i (mem_univ _)
    obtain ⟨-, _, _, -, ca⟩ := b
    refine ⟨c', x', c'', af, fun c h x H et nt run deal => ?_⟩
    subst et
    obtain ⟨x₂, r₂, go⟩ := early_step (a := a) (z := z) (H := H) (σ := σ) (σ' := σ) (cf := c') f.honest hm f.dith J h0 nt ca run deal fl e'
    rw [fl]
    exact go _ fun H' h' _ nt' t' => ⟨_, ⟨h', x₂, rfl, nt', t', r₂⟩, by rw [done, early]; exact .pure _⟩
  | k + 1, n, c', th, w, e, h0, b => by
    obtain ⟨x', c'', e', b'⟩ := before_step f h0 (by omega) b
    obtain ⟨s, k', fl, -⟩ := f.calm.fly n (by omega) i (mem_univ _)
    obtain ⟨-, _, _, -, ca⟩ := b
    obtain ⟨cN, xf, cf, af, ih⟩ := early_all hm f J done hu hq k (n + 1) (th := x'.1) (w := x'.2) (by omega) (Nat.succ_ne_zero _) b'
    refine ⟨cN, xf, cf, af, fun c h x H et nt run deal => ?_⟩
    subst et
    obtain ⟨x₂, r₂, go⟩ := early_step (a := a) (z := z) (H := H) (σ := σ) (σ' := σ) (cf := cN) f.honest hm f.dith J h0 nt ca run deal fl e'
    rw [fl]
    exact go _ fun H' h' _ nt' t' => ih c' h' x₂ H' t' nt' r₂ fun u => absurd u (by omega)
end MoulinMajority.Sealed.Identify
