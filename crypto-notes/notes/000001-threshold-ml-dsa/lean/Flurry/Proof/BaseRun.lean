import Flurry.Proof.BaseHooks
import Common.MLDSA
import Common.Basic
import Common.Oracle
import Common.Tools.Mean
import Common.Dist
import Common.Prog
import Common.Laws
/-! # From parts that keep a relation to steps, runs and chances -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Q' Z Z' σ τ α β γ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
variable {g : (z : Z) → V z} {g' : (z : Z') → V' z} {c : Code G σ V} {c' : Code G τ V'} {rho : Rho} {A : Mat}
  {SH : (x : GIn G) → x.Ans → σ → Prop} {SF : Bytes → Out → σ → Prop} {I : Mem G → Prop} {S : Mem G → σ → τ → Prop}
  {B : Mem G → σ → Prop} {m : Mem G}

/-- A party's call in front: it keeps the relation T, and its fact joins those on the left state. -/
theorem ALe.told {T : σ → τ → Prop} {P : σ → Prop} {E : α → σ → Prop} {p : Act σ V α} {p' : Act τ V' α}
    {f : α → Act σ V β} {f' : α → Act τ V' β} {Post : Option β → σ → τ → Prop} {Bad : Option β → σ → Prop}
    (h : ALe g g' T p p' fun _ => T) (t : Tells g c p E) (hP : Noted c P)
    (hf : ∀ a, ALe g g' (fun s t => T s t ∧ P s ∧ E a s) (f a) (f' a) Post Bad) (hn : ∀ s t, T s t → Post none s t) :
    ALe g g' (fun s t => T s t ∧ P s) (p >>= f) (p' >>= f') Post Bad :=
  (h.and_left (t.2 P hP)).bind (fun a s u hs => hf a s u ⟨hs.1, hs.2.1, hs.2.2 a rfl⟩) fun s u hs => hn s u hs.1
section Calls
variable {T : σ → τ → Prop} (hn : ∀ y d s t, T s t → T (c.note y d s) (c'.note y d t))
include hn
theorem H_le (hh : ∀ x s t, T s t → Common.fixed g (c.g x s) = Common.fixed g' (c'.g x t)) (x) :
    ALe g g' T (c.callG x) (c'.callG x) fun _ => T := fun s t hst F F' _ hF => by
  simp only [Code.callG, OptionT.run_mk, fx_map, mean_map, hh x s t hst]
  exact mean_mono _ fun v _ => hF _ _ _ (by cases mark x v; exacts [hst, hn _ _ s t hst])
theorem fips_le (hf : ∀ y s t, T s t → Common.fixed g (c.h y s) = Common.fixed g' (c'.h y t)) (y) :
    ALe g g' T (liftM (c.callH y)) (liftM (c'.callH y)) fun _ => T := fun s t hst F F' _ hF => by
  simp only [lift_run, Code.callH, fx_map, mean_map, hf y s t hst]
  exact mean_mono _ fun v _ => hF _ _ _ (hn _ _ s t hst)
theorem pads_le (hh : ∀ x s t, T s t → Common.fixed g (c.g x s) = Common.fixed g' (c'.g x t)) (D st sd d) :
    ALe g g' T (c.pads D st sd d) (c'.pads D st sd d) fun _ => T :=
  .each fun _ => .ite _ (fun _ => (H_le hn hh _).bind (fun _ => .test_bind _ (fun _ => .pure _ fun _ _ h => h)
    fun _ _ _ h => h) fun _ _ h => h) fun _ => .pure _ fun _ _ h => h
end Calls
theorem noted_true : Noted c fun _ => True := fun _ _ _ _ => trivial
theorem Hook.close {Pre : σ → τ → Prop} {p : Act σ V α} {p' : Act τ V' α} {m0 : Mem G} {e : α → Mem G}
    (h : Hook g g' I S B Pre p p' m0 e) (v : α → β) :
    Hook g g' I S B Pre (p >>= fun a => pure (v a, e a)) (p' >>= fun a => pure (v a, e a)) m0 (·.2) :=
  ALe.bind_bad h (fun _ => .pure _ fun _ _ h => h) (fun _ _ h => h) (fun _ => .need (some _) fun _ h => h) fun _ h => h
theorem map_front {p : Act σ R α} (e : α → β) (f : β → Act σ R γ) : (e <$> p) >>= f = p >>= fun a => f (e a) :=
  bind_map_left ..
theorem inner_le (hs : Sees g c SH SF) (h : Hooks g g' c c' rho A SH SF I S B m) (x : Call G) :
    Hook g g' I S B (S m) (inner c rho A m x) (inner c' rho A m x) (m.refused x) (·.2) := by
  have H := H_le h.note h.h; have Fi := fips_le h.note h.f; have Pa := pads_le h.note h.h
  have front {α} {p : Act σ V α} {p' : Act τ V' α} {Post Bad} (k : ALe g g' (fun s t => S m s t ∧ True) p p' Post Bad) :
      ALe g g' (S m) p p' Post Bad := fun s t hst => k s t ⟨hst, trivial⟩
  cases x with
  | g x =>
    intro s t hst F F' _ hF
    simp only [inner, OptionT.run_mk, fx_map, mean_map, h.h x s t hst]
    exact mean_mono _ fun v _ => hF _ _ _ hst
  | h y =>
    intro s t hst F F' _ hF
    simp only [inner, OptionT.run_mk, fx_map, mean_map, h.f y s t hst]
    exact mean_mono _ fun v _ => hF _ _ _ hst
  | name i p => exact .pure _ (h.name i p)
  | peek => exact .pure _ fun _ _ h => h
  | offer grp i => exact .test_bind _ (fun hi => (h.offer grp i hi).close id) fun _ _ _ h => h
  | «open» o e sum =>
    refine .need_bind _ (fun a ha => .test_bind _ (fun ok => front (.told (H _) (hs.H _) noted_true (fun kid => ?_)
      fun _ _ h => h)) fun _ _ _ h => h) fun _ _ _ h => h
    exact fun s t k => (h.open o e a sum kid ha ok).close id s t ⟨k.1, k.2.2⟩
  | finish κ sp sum =>
    refine .need_bind _ (fun k hk => ?_) fun _ _ _ h => h
    cases hd : k.done with
    | some d => exact .pure _ fun _ _ h => h
    | none =>
      refine front (.told (Pa _ _ _ _) (hs.pads ..) noted_true (fun pad => ?_) fun _ _ h => h)
      simp only [Code.turns, map_front]
      refine .told (H _) (hs.H _) (noted_true.and ((hs.pads ..).1 pad)) (fun w => ?_) fun _ _ h => h
      exact fun s t u => (h.keep κ k sp sum pad w hk hd).close id s t ⟨u.1, u.2.1.2, u.2.2⟩
  | agree κ j =>
    exact .need_bind _ (fun k hk => .test_bind _ (fun ok => (h.agree κ k j hk ok).close id) fun _ _ _ h => h) fun _ _ _ h => h
  | vouch κ =>
    exact .need_bind _ (fun k hk => .need_bind _ (fun d hd => .test_bind _
      (fun hb => .pure _ fun s t => h.vouch κ k d s t hk hd hb.1 hb.2) fun _ _ _ h => h) fun _ _ _ h => h) fun _ _ _ h => h
  | check κ tag =>
    refine .need_bind _ (fun k hk => .need_bind _ (fun d hd => .test_bind _ (fun hm => ?_) fun _ _ _ h => h)
      fun _ _ _ h => h) fun _ _ _ h => h
    refine ALe.bind_bad (h.check κ k d tag hk hd hm) (fun ok => .test_bind _ (fun a => .pure _ fun _ _ u => ?_)
      fun a _ _ u => ?_) (fun _ _ h => h) (fun ok s b r hr => ?_) fun _ h => h
    · simpa only [Option.elim, if_pos a] using u
    · simpa only [Option.elim, if_neg a, Mem.refused] using u
    · by_cases a : ∀ j, ok j
      · simp only [act_run_bind, test_run, if_pos a, pure_bind, act_run_pure, fx_pure, PMF.mem_support_pure_iff] at hr
        subst hr; simpa only [Option.elim, if_pos a] using b
      · simp only [act_run_bind, test_run, if_neg a, pure_bind, fx_pure, PMF.mem_support_pure_iff] at hr
        subst hr; simpa only [Option.elim, if_neg a, Mem.refused] using b
  | commit κ => exact .need_bind _ (fun k hk => (h.commit κ k hk).close id) fun _ _ _ h => h
  | reveal κ τ salt T L sum msg =>
    refine .need_bind _ (fun k hk => .need_bind _ (fun d hd => .need_bind _ (fun a ha => .test_bind _ (fun ok => ?_)
      fun _ _ _ h => h) fun _ _ _ h => h) fun _ _ _ h => h) fun _ _ _ h => h
    simp only [lift_muOf, LawfulMonad.bind_assoc, pure_bind]
    refine front (.told (Fi _) (hs.fips _) noted_true (fun o => .told (Fi _) (hs.fips _) (noted_true.and (hs.keepF _ o))
      (fun o' => ?_) fun _ _ h => h) fun _ _ h => h)
    exact fun s t u => (h.reveal κ τ k d a _ salt T L sum msg hk hd ha ok).close id s t ⟨u.1, o, o', u.2.1.2, u.2.2, rfl⟩
  | answer τ sd =>
    refine .need_bind _ (fun a ha => .need_bind _ (fun ct hc => .need_bind _ (fun k hk => ?_) fun e s t h => ?_)
      fun e s t h => ?_) fun e s t h => ?_
    rotate_left
    · rwa [Option.elim, show m.refused (.answer τ sd) = m from if_neg (by simp [ha, e])]
    · rwa [Option.elim, show m.refused (.answer τ sd) = m from if_neg (by simp [ha, e])]
    · rwa [Option.elim, show m.refused (.answer τ sd) = m from if_neg (by simp [e])]
    rw [show m.refused (.answer τ sd) = m.taken τ from if_pos ⟨a, ct, k, ha, hc, hk⟩]
    have tk s t := h.taken τ a ct k s t ha hc hk
    refine front (.told (Pa _ _ _ _) (hs.pads ..) noted_true (fun pad => ?_) tk)
    simp only [Code.spins, map_front]
    have n1 := noted_true.and ((hs.pads ct.S k.token sd ct.L).1 pad)
    have n2 w := n1.and (hs.keepH (.spin ct.kid ct.mu ct.salt ct.S ct.L) w)
    refine .told (H _) (hs.H _) n1 (fun w => .told (Fi _) (hs.fips _) (n2 w) (fun out =>
      .told (Fi _) (hs.fips _) ((n2 w).and (hs.keepF _ out)) (fun o => .told (H _) (hs.H _)
        (((n2 w).and (hs.keepF _ out)).and (hs.keepF _ o)) (fun β => ?_) tk) tk) tk) tk
    exact fun s t u => (h.answer τ sd a ct k pad w out o β ha hc hk).close (fun z => (shown (G := G) (sampleInBall o) z, β)) s t
      ⟨u.1, u.2.1.1.1.1.2, u.2.1.1.1.2, u.2.1.1.2, u.2.1.2, u.2.2⟩
  | enter grp i r ds sum v =>
    refine .test_bind _ (fun ok => ?_) fun _ _ _ h => h
    simp only [Code.turns, map_front]
    refine front (.told (H _) (hs.H _) noted_true (fun w => ?_) fun _ _ h => h)
    exact fun s t u => (h.enter grp i r ds sum v w ok.1 ok.2.1 ok.2.2).close id s t ⟨u.1, u.2.2⟩
  | give κ j nu γ =>
    exact .need_bind _ (fun k hk => .test_bind _ (fun ok => (h.give κ k j nu γ hk ok.1 ok.2).close id) fun _ _ _ h => h)
      fun _ _ _ h => h
  | take κ J γ tag =>
    exact .need_bind _ (fun k hk => .need_bind _ (fun nu hn => (h.take κ k nu J γ tag hk hn).close _) fun _ _ _ h => h)
      fun _ _ _ h => h
/-- The relation of whole states. -/
def Both (I : Mem G → Prop) (S : Mem G → σ → τ → Prop) (x : Mem G × σ) (y : Mem G × τ) : Prop :=
  x.1 = y.1 ∧ I x.1 ∧ S x.1 x.2 y.2
/-- A step keeps the relation, with equal histories and replies, but for bad states. -/
theorem step_rel (hs : Sees g c SH SF) (h : ∀ m, I m → Hooks g g' c c' rho A SH SF I S B m)
    (keep : ∀ x s, I s.1 → ∀ r ∈ (atFixed g c rho A x s).support, I r.2.1) (x : Call G) (s : Mem G × σ) (t : Mem G × τ)
    (F : x.Reply × Mem G × σ → ℝ≥0∞) (F' : x.Reply × Mem G × τ → ℝ≥0∞) (r : Both I S s t)
    (hB : ∀ a s', B s'.1 s'.2 → F (a, s') = 0) (hF : ∀ a s' t', Both I S s' t' → F (a, s') ≤ F' (a, t')) :
    mean (atFixed g c rho A x s) F ≤ mean (atFixed g' c' rho A x t) F' := by
  obtain ⟨m, s⟩ := s; obtain ⟨_, t⟩ := t; obtain ⟨rfl, hi, hr⟩ := r
  rw [mean_congr _ (g' := fun r => if I r.2.1 then F r else 0) fun r hr => (if_pos (keep x _ hi r hr)).symm]
  simp only [atFixed, step_run, fx_map, mean_map]
  refine inner_le hs (h m hi) x s t hr _ _ (fun a s' b => ?_) fun a s' t' b => ?_
  · split_ifs with e; exacts [hB _ _ (b.resolve_right fun n => n e), rfl]
  · split_ifs with e; exacts [hF _ _ _ ⟨rfl, e, b⟩, zero_le]
/-- The shape of the last check, with its inputs as unnamed maps. -/
theorem reading_shape (A : Mat) (rho : Rho) (f : Forgery G) : ∃ (y1 y3 : Bytes) (y2 : Out → Bytes) (y4 : Out → Out → Bytes)
    (ok : Out → Prop) (x : Out → Out → Read), ∀ (Q σ α : Type) (R : Q → Type) (c : Code G σ R)
    (E : Forgery G → Prop → Read → Mem G → σ → α), reading c A E rho f =
      c.callH y1 >>= fun o1 => c.callH (y2 o1) >>= fun o2 => c.callH y3 >>= fun o3 => c.callH (y4 o2 o3) >>= fun o4 =>
      c.callH y1 >>= fun o5 => c.callH (y2 o5) >>= fun o6 => c.callH y3 >>= fun o7 => pure (E f (ok o4) (x o6 o7)) :=
  ⟨_, _, _, _, _, _, fun _ _ _ _ c E => reading_eq c A E rho f⟩
/-- The last check keeps a relation that notes keep. -/
theorem ends_le {T : σ → τ → Prop} {W : Forgery G → Prop → Read → Mem G → σ → Prop}
    {W' : Forgery G → Prop → Read → Mem G → τ → Prop} (hn : ∀ y d s t, T s t → T (c.note y d s) (c'.note y d t))
    (hf : ∀ y s t, T s t → Common.fixed g (c.h y s) = Common.fixed g' (c'.h y t))
    (hW : ∀ f ok x s t, T s t → W f ok x m s → W' f ok x m t) (f s t) (h : T s t) :
    ends g c A W rho f (m, s) ≤ ends g' c' A W' rho f (m, t) := by
  have k {β β'} (y) (u : Out → StateT σ (Prog Z V) β) (u' : Out → StateT τ (Prog Z' V') β') (F F') (s t) (h : T s t)
      (hu : ∀ o s t, T s t → mean (Common.fixed g (u o s)) F ≤ mean (Common.fixed g' (u' o t)) F') :
      mean (Common.fixed g ((c.callH y >>= u) s)) F ≤ mean (Common.fixed g' ((c'.callH y >>= u') t)) F' := by
    show mean (Common.fixed g (c.callH y s >>= _)) F ≤ mean (Common.fixed g' (c'.callH y t >>= _)) F'
    simp only [Code.callH, fx_bind, fx_map, mean_bind, mean_map, hf y s t h]
    exact mean_mono _ fun o _ => hu o _ _ (hn _ _ s t h)
  have k0 {β} (a : β) (F) (s : σ) : mean (Common.fixed g ((pure a : StateT σ (Prog Z V) β) s)) F = F (a, s) := mean_pure _ _
  have k1 {β} (a : β) (F) (t : τ) : mean (Common.fixed g' ((pure a : StateT τ (Prog Z' V') β) t)) F = F (a, t) := mean_pure _ _
  obtain ⟨y1, y3, y2, y4, ok, x, e⟩ := reading_shape A rho f
  rw [ends, ends, e, e]
  refine k _ _ _ _ _ s t h fun _ s t h => ?_
  refine k _ _ _ _ _ s t h fun _ s t h => ?_
  refine k _ _ _ _ _ s t h fun _ s t h => ?_
  refine k _ _ _ _ _ s t h fun _ s t h => ?_
  refine k _ _ _ _ _ s t h fun _ s t h => ?_
  refine k _ _ _ _ _ s t h fun _ s t h => ?_
  refine k _ _ _ _ _ s t h fun _ s t h => ?_
  rw [k0, k1]; exact ind_mono (hW f _ _ s t h)
/-- The last check accepts no state with a property that notes keep and that W excludes. -/
theorem ends_zero {P : σ → Prop} {W : Forgery G → Prop → Read → Mem G → σ → Prop} (hn : Noted c P)
    (hW : ∀ f ok x s, P s → ¬ W f ok x m s) (f s) (h : P s) : ends g c A W rho f (m, s) = 0 :=
  (mean_ind_eq_zero _ _).2 fun r hr => by
    obtain ⟨hp, ok, x, e⟩ := fx_leaves g (reading_frame hn A W rho f s h) r hr
    rw [e]; exact hW f ok x _ hp
/-- The whole run, for one A and rho. -/
theorem worth_rel {W : Forgery G → Prop → Read → Mem G → σ → Prop} {W' : Forgery G → Prop → Read → Mem G → τ → Prop}
    (hs : Sees g c SH SF) (h : ∀ m, I m → Hooks g g' c c' rho A SH SF I S B m)
    (keep : ∀ x s, I s.1 → ∀ r ∈ (atFixed g c rho A x s).support, I r.2.1)
    (stay : ∀ x s, B s.1 s.2 → ∀ r ∈ (atFixed g c rho A x s).support, B r.2.1 r.2.2) (hn : ∀ m, Noted c (B m))
    (zero : ∀ f ok x m s, B m s → ¬ W f ok x m s) (last : ∀ f ok x m s t, I m → S m s t → W f ok x m s → W' f ok x m t)
    (p : Prog (Call G) Call.Reply (Forgery G)) (s t) (r : Both I S s t) :
    worth (atFixed g c rho A) (ends g c A W rho) p s ≤ worth (atFixed g' c' rho A) (ends g' c' A W' rho) p t := by
  refine (worth_le_bad (Both I S) (fun s => B s.1 s.2) stay (fun f s b => ends_zero (hn s.1) (fun f ok x => zero f ok x s.1) f s.2 b)
    ?_ (step_rel hs h keep) p).2 s t r
  rintro f ⟨m, s⟩ ⟨_, t⟩ ⟨rfl, hi, hr⟩
  exact ends_le (h m hi).note (h m hi).f (fun f ok x s t => last f ok x m s t hi) f s t hr
/-- A guarded code keeps a lasting property of the history. -/
theorem Lasting.keep (h : Lasting I) (g : (z : Z) → V z) (c : Code G σ V) (rho A x) (s : Mem G × σ) (hi : I s.1) :
    ∀ r ∈ (atFixed g (guard c) rho A x s).support, I r.2.1 := fx_leaves g (h.step _ _ _ c rho A x s hi)
/-- Two games on the plain oracles, compared at each fixed oracle, A and rho, from fixed first states. -/
theorem game_le {c : Mat → Code G σ (Plain G)} {c' : Mat → Code G τ (Plain G)} {W W'} {s : σ} {t : τ} (𝒜 : Attacker G)
    (h : ∀ g A rho, worth (atFixed g (c A) rho A) (ends g (c A) A W rho) (𝒜 rho A) (.empty, s) ≤
      worth (atFixed g (c' A) rho A) (ends g (c' A) A W' rho) (𝒜 rho A) (.empty, t)) :
    chance (game c (pure s) W 𝒜) ≤ chance (game c' (pure t) W' 𝒜) := by
  simpa using chance_le 1 0 fun g => by
    simp only [mean_game, mean_pure', one_mul, add_zero]
    exact mean_mono _ fun A _ => mean_mono _ fun rho _ => h g A rho
end Flurry
