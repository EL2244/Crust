import Common.Hops.Proof.Eval
import Rime.Estimates.Repair.Proof.KeyGeneration.PrfSpare
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Prf
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Kem
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type} (C' : PieceSet G) (ld : Party G)
theorem noDraw_seen (s : Box' T) (c : Party G → Key) : NoDraw (answer C' ld 9 (.seen c) s) := by
  change NoDraw (refuse C' ld 9 s (.seen c))
  unfold refuse; split_ifs
  · trivial
  refine noDraw_map _ ?_
  simp only [act]
  repeat' first
    | exact trivial | exact noDraw_call _
    | refine noDraw_optionBind ?_ fun _ => ?_ | refine noDraw_bind ?_ fun _ => ?_
    | refine noDraw_each fun _ => ?_ | (unfold Keygen.must; split <;> exact trivial) | (unfold read) | dsimp only | split | split_ifs
  all_goals done
theorem eval_seen (g : (z : Ora T ⊕ Cell G) → Below T z) (s : Box' T) (c : Party G → Key) :
    (Hop.eval g (answer C' ld 9 (.seen c) s)).2.toss = s.toss ∧ ((Hop.eval g (answer C' ld 9 (.seen c) s)).2.seen = s.seen ∨
      ∃ t ∈ s.toss, (∀ y ∈ s.seen, y.1 = c) ∧ ∃ A, (Hop.eval g (answer C' ld 9 (.seen c) s)).2.seen =
        some (c, (g (.inr (.rho t.2.1 (update c G.W.h 0)))).1, (g (.inr (.rho t.2.1 (update c G.W.h 0)))).2, A)) := by
  have ha : answer C' ld 9 (.seen c) s = refuse C' ld 9 s (.seen c) := rfl
  rw [ha]
  unfold refuse
  by_cases l : s.lost ∨ s.won
  · simp only [l, ↓reduceIte]; exact ⟨rfl, .inl rfl⟩
  simp only [l, ↓reduceIte]
  rw [eval_map]
  generalize he : Hop.eval g (act C' ld 9 s (.seen c)).run = e
  cases e with
  | none => exact ⟨rfl, .inl rfl⟩
  | some r =>
    simp only [act, eval_optionBind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨k, V, cs, ds⟩, ht, pid, -, u, -, d, -, u2, hm, rs, hrs, A, -, e⟩ := he
    have ht' : s.toss = some (k, V, cs, ds) := ht
    have hP : c G.W.h = k ∧ (∀ j, if Honest j then j ≠ G.W.h → c j = cs j else d j = ds j) ∧ ∀ x ∈ s.seen, x.1 = c := by
      unfold Keygen.must at hm; split_ifs at hm with hP
      · exact hP
      · cases hm
    have hr : read ld 9 s (.rho V c) = cell (.rho V (update c G.W.h 0)) := by
      unfold read; rw [ht']; simp [hP.1]
    have hrs' : rs = g (.inr (.rho V (update c G.W.h 0))) := by
      have h2 : Hop.eval g (OptionT.run (hash ld 9 s (.rho V c))) = some (Hop.eval g (read ld 9 s (.rho V c))) :=
        eval_optionLift g _
      have : some (Hop.eval g (read ld 9 s (.rho V c))) = some rs := h2.symm.trans hrs
      rw [hr] at this; exact (Option.some.inj this).symm
    have e' := Option.some.inj e
    subst e' hrs'
    exact ⟨rfl, .inr ⟨(k, V, cs, ds), ht', hP.2.2, A, rfl⟩⟩
theorem TabRel.none {s : Box' T} (h : s.seen = Option.none) : TabRel C' ld s (fun _ => Option.none) (fun _ => Option.none) := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun sid P x kc => ?_, fun _ _ _ => rfl, fun sid x pc => ?_, fun _ => rfl,
    fun _ => rfl, fun y hy => ?_⟩
  · obtain ⟨⟨⟨hs, -⟩, -⟩, -⟩ := kc; simp [h] at hs
  · obtain ⟨-, ⟨y, hy, -⟩, -⟩ := pc; simp [h] at hy
  · simp [h] at hy
theorem shown_mono {lv : ℕ} {s s' : Box' T} {x : Op T} (u : Stepped ld lv s x s') :
    ∀ m ∈ s.shown.map (·.1), m ∈ s'.shown.map (·.1) := by
  rcases u with rfl | ⟨-, -, rfl | u⟩
  · exact fun _ => id
  · exact fun _ => id
  cases x
  case deal =>
    obtain ⟨k, e | ⟨C, y, e, -⟩⟩ := u
    · exact fun m h => by rw [show s'.shown = s.shown from e]; exact h
    · exact fun m h => by rw [e, List.map_append]; exact List.mem_append_left _ h
  case star => obtain ⟨rfl, -, -⟩ := u; exact fun _ => id
  case send => exact fun m h => by rw [show s'.shown = s.shown from u.1.shown]; exact h
  case take => exact fun m h => by rw [show s'.shown = s.shown from u.1.shown]; exact h
  case tries => obtain ⟨-, r, rfl⟩ := u; exact fun _ => id
  all_goals exact fun m h => by rw [u.shown]; exact h
theorem dead_anti {s s' : Box' T} (sh : ∀ m ∈ s.shown.map (·.1), m ∈ s'.shown.map (·.1)) {z : Ora T ⊕ Cell G}
    (d : Dead C' s' z) : Dead C' s z := by
  rcases z with z | c
  · exact d
  cases c with
  | hid st x => exact d.imp (fun ⟨a, m, hm, hs⟩ => ⟨a, m, hm, fun q => hs (sh m q)⟩) id
  | _ => exact d
theorem final_mono {x : Op T} {s s' : Box' T} (w : Grows x s s') (f : Final s) : Final s' := by
  obtain ⟨⟨hs, ms, hms, hm⟩, hl⟩ := f
  exact ⟨⟨w.seen hs, ms, w.star ms hms, fun a ha => w.made _ (hm a ha)⟩, fun i hi => w.shares i (hl i hi)⟩
theorem keyCanon_mono {x : Op T} {s s' : Box' T} (w : Grows x s s') (sd : ∀ y ∈ s.seen, ∃ y' ∈ s'.seen, y'.2.2.1 = y.2.2.1)
    {sid P x'} (kc : KeyCanon C' s sid P x') : KeyCanon C' s' sid P x' := by
  obtain ⟨f, hm, ⟨y, hy, rfl⟩, hP, ⟨ms, hms, rfl⟩, hx⟩ := kc
  have seeds : s'.seeds = s.seeds := w.seeds.resolve_right fun ⟨i, hi, e⟩ => by have := f.2 i hi; simp [e] at this
  obtain ⟨y', hy', e⟩ := sd y hy
  have kl : keyList C' s' ms y.2.2.1 P = keyList C' s ms y.2.2.1 P := by simp only [keyList, seedAt, seeds]
  refine ⟨final_mono w f, hm, ⟨y', hy', e⟩, hP, ⟨ms, w.star ms hms, kl.symm⟩, fun m h => ?_⟩
  obtain ⟨ms0, hms0, a, ha, e0⟩ := hx m h
  exact ⟨ms0, w.star ms0 hms0, a, ha, e0⟩
theorem pieceCanon_mono {x : Op T} {s s' : Box' T} (w : Grows x s s') (sd : ∀ y ∈ s.seen, ∃ y' ∈ s'.seen, y'.2.2.1 = y.2.2.1)
    {sid x'} (pc : PieceCanon ld s sid x') : PieceCanon ld s' sid x' := by
  obtain ⟨hl, ⟨y, hy, rfl⟩, ms, hms, rfl⟩ := pc
  obtain ⟨y', hy', e⟩ := sd y hy
  exact ⟨hl, ⟨y', hy', e⟩, ms, w.star ms hms, rfl⟩
theorem moved_mono {x : Op T} {s s' : Box' T} (w : Grows x s s') (sd : ∀ y ∈ s.seen, ∃ y' ∈ s'.seen, y'.2.2.1 = y.2.2.1)
    {z : Ora T ⊕ Cell G} (h : Moved C' ld s z) : Moved C' ld s' z := by
  rcases z with z | c
  · exact h.elim
  cases c with
  | hid st x =>
    cases st with
    | key sid P => exact keyCanon_mono C' w sd h
    | piece sid C => exact ⟨h.1, pieceCanon_mono ld w sd h.2⟩
    | dealt => exact h.elim
  | _ => exact h.elim
theorem TabRel.step {s s' : Box' T} {x : Op T} (v' : Valid s') {U U' : Tab (Below T)} (r : TabRel C' ld s U U')
    (sh : ∀ m ∈ s.shown.map (·.1), m ∈ s'.shown.map (·.1)) (w : Grows x s s')
    (sd : ∀ y ∈ s.seen, ∃ y' ∈ s'.seen, y'.2.2.1 = y.2.2.1)
    (sr : ∀ y ∈ s'.seen, ∀ t ∈ s'.toss, ∀ g, Agrees U g → g (.inr (.rho t.2.1 (update y.1 G.W.h 0))) = (y.2.1, y.2.2.1)) :
    TabRel C' ld s' U U' := by
  have mm {z} (h : Moved C' ld s z) : Moved C' ld s' z := moved_mono C' ld w sd h
  refine ⟨fun z hz => ?_, fun z hz hm hs => r.quiet z (dead_anti C' sh hz) (fun h => hm (mm h)) hs, fun sid P x kc => ?_,
    fun P hP hn => r.spares P hP fun sid x kc => hn sid x (keyCanon_mono C' w sd kc), fun sid x pc => ?_,
    fun hn => r.nopiece fun sid x pc => hn sid x (pieceCanon_mono ld w sd pc), r.left, sr⟩
  · by_cases hd : Dead C' s z
    · have nm : ¬ Moved C' ld s z := fun h => hz (dead_moved C' ld v' (mm h))
      have ns : ∀ st, z ≠ .inr (.hid st []) := fun st e => hz (e ▸ .inr rfl)
      exact (r.quiet z hd nm ns).1.trans (r.quiet z hd nm ns).2.symm
    · exact r.off z hd
  · by_cases old : KeyCanon C' s sid P x
    · exact r.keys sid P x old
    · have dz : Dead C' s (.inr (.hid (.key sid P) x)) := dead_anti C' sh (dead_key C' v' kc)
      have xne : x ≠ [] := by obtain ⟨-, ⟨m, hm⟩, -⟩ := kc; rintro rfl; simp at hm
      have q := r.quiet _ dz old fun st e => xne (by cases e; rfl)
      have hP : P ≠ ∅ := by obtain ⟨-, -, -, ⟨a, j, -, -, rfl⟩, -⟩ := kc; exact Finset.insert_ne_empty _ _
      have sp := r.spares P hP fun sid0 x0 kc0 => old (by
        obtain ⟨h1, h2⟩ := key_unique C' (keyCanon_mono C' w sd kc0) kc; subst h1; subst h2; exact kc0)
      exact ⟨sp.trans q.1.symm, q.2⟩
  · by_cases old : PieceCanon ld s sid x
    · exact r.piece sid x old
    · have dz : Dead C' s (.inr (.hid (.piece sid C') x)) := dead_anti C' sh (dead_piece C' ld v' pc)
      have xne : x ≠ [] := by obtain ⟨-, -, -, -, rfl⟩ := pc; simp
      have q := r.quiet _ dz (fun h => old h.2) fun st e => xne (by cases e; rfl)
      have np := r.nopiece fun sid0 x0 pc0 => old (by
        obtain ⟨h1, h2⟩ := piece_unique ld (pieceCanon_mono ld w sd pc0) pc; subst h1; subst h2; exact pc0)
      rw [q.1, q.2, np]; exact ⟨rfl, rfl⟩
theorem seen_path {s : Box' T} {c : Party G → Key} {U : Tab (Below T)} (ts : s.seen.isSome → s.toss.isSome)
    (rho : ∀ y ∈ s.seen, ∀ t ∈ s.toss, ∀ g, Agrees U g → g (.inr (.rho t.2.1 (update y.1 G.W.h 0))) = (y.2.1, y.2.2.1))
    {a} (ha : a ∈ (lazyT (lawBelow T) (answer C' ld 9 (.seen c) s) U).support) :
    (∀ y ∈ s.seen, ∃ y' ∈ a.1.2.seen, y'.2.2.1 = y.2.2.1) ∧
    (∀ y ∈ a.1.2.seen, ∀ t ∈ a.1.2.toss, ∀ g, Agrees a.2 g → g (.inr (.rho t.2.1 (update y.1 G.W.h 0))) = (y.2.1, y.2.2.1)) ∧
    (a.1.2.seen.isSome → a.1.2.toss.isSome) := by
  have fx (g : (z : Ora T ⊕ Cell G) → Below T z) (hg : Agrees a.2 g) : a.1 = Hop.eval g (answer C' ld 9 (.seen c) s) := by
    have := fixed_of_path (noDraw_seen C' ld s c) ha hg
    rw [fixed_eval g (noDraw_seen C' ld s c)] at this
    have h : Hop.eval g (answer C' ld 9 (.seen c) s) ∈ (PMF.pure (Hop.eval g (answer C' ld 9 (.seen c) s))).support :=
      (PMF.mem_support_pure_iff _ _).2 rfl
    rw [this] at h
    exact ((PMF.mem_support_pure_iff _ _).1 h).symm
  have ext := grows _ _ a ha
  obtain ⟨g0, hg0⟩ := exists_agrees (lawBelow T) a.2
  refine ⟨fun y hy => ?_, fun y hy t ht g hg => ?_, fun h => ?_⟩
  · obtain ⟨-, e | ⟨t, ht, hc, A, e⟩⟩ := eval_seen C' ld g0 s c
    · exact ⟨y, by rw [fx g0 hg0, e]; exact hy, rfl⟩
    · refine ⟨_, by rw [fx g0 hg0, e]; rfl, ?_⟩
      have := rho y hy t ht g0 (ext.agrees hg0)
      rw [hc y hy] at this
      exact congrArg Prod.snd this
  · obtain ⟨et, e | ⟨t', ht', hc, A, e⟩⟩ := eval_seen C' ld g s c
    · rw [fx g hg, e] at hy; rw [fx g hg, et] at ht
      exact rho y hy t ht g (ext.agrees hg)
    · rw [fx g hg, e] at hy; rw [fx g hg, et, ht'] at ht
      cases ht; cases hy
      rfl
  · obtain ⟨et, e | ⟨t, ht, -, -, -⟩⟩ := eval_seen C' ld g0 s c
    · rw [fx g0 hg0, e] at h; rw [fx g0 hg0, et]; exact ts h
    · rw [fx g0 hg0, et, ht]; rfl
theorem nine_le (cov : Cov C' ld) (c : Win) (B : Caller T) :
    (boxed C' ld 9 T c).chance B ≤ (spareGame C' ld c).chance B := by
  rw [boxed_eq]
  refine on_tab (fun s U t U' => s = t ∧ Valid s ∧ (s.seen.isSome → s.toss.isSome) ∧ TabRel C' ld s U U') ?_ ?_ ?_ B
  · exact .same _ fun x => .pure ⟨rfl, rfl, Valid.of_none rfl rfl rfl, fun h => by simp at h, TabRel.none C' ld rfl⟩
  · rintro x s U _ U' ⟨rfl, v, ts, r⟩
    have c1 := ren (ν := lawBelow T) (S := Dead C' s) (S₀ := Moved C' ld s) (R := TabRel C' ld s) (ρ := spare C' ld s)
      (spare_idle C' ld s) (fun U U' r => r.off) (fun U U' z val hz h0 r => r.upd C' ld v hz h0 val)
      (fun z hm U U' r => loc C' ld cov v r hm) (answer C' ld 9 x s) (avoid C' ld cov v x) U U' r
    refine (c1.left (P := fun a => Stepped ld 9 s x a.1.2 ∧ Grows x s a.1.2 ∧ Valid a.1.2 ∧ ∀ c, x = .seen c →
        (∀ y ∈ s.seen, ∃ y' ∈ a.1.2.seen, y'.2.2.1 = y.2.2.1) ∧
        (∀ y ∈ a.1.2.seen, ∀ t ∈ a.1.2.toss, ∀ g, Agrees a.2 g → g (.inr (.rho t.2.1 (update y.1 G.W.h 0))) = (y.2.1, y.2.2.1)) ∧
        (a.1.2.seen.isSome → a.1.2.toss.isSome))
      fun a ha => ⟨leaves_of_path (answer_steps C' ld 9 s x) a ha, leaves_of_path (grows_answer C' ld 9 s x) a ha,
        leaves_of_path (valid_steps C' ld 9 v x) a ha, fun c e => by subst e; exact seen_path C' ld ts r.rho ha⟩).mono ?_
    rintro a b ⟨⟨e, r'⟩, u, w, v', sp⟩
    have frame : (∀ c, x ≠ .seen c) → (∀ y ∈ s.seen, ∃ y' ∈ a.1.2.seen, y'.2.2.1 = y.2.2.1) ∧
        (∀ y ∈ a.1.2.seen, ∀ t ∈ a.1.2.toss, ∀ g, Agrees a.2 g → g (.inr (.rho t.2.1 (update y.1 G.W.h 0))) = (y.2.1, y.2.2.1)) ∧
        (a.1.2.seen.isSome → a.1.2.toss.isSome) := fun hx => by
      have hs := w.seenEq hx
      have tt : ∀ y ∈ s.seen, ∃ t0, s.toss = some t0 ∧ a.1.2.toss = some t0 := fun y hy => by
        obtain ⟨t0, ht0⟩ := Option.isSome_iff_exists.1 (ts (Option.isSome_iff_exists.2 ⟨y, hy⟩))
        exact ⟨t0, ht0, w.toss t0 ht0⟩
      refine ⟨fun y hy => ⟨y, hs ▸ hy, rfl⟩, fun y hy t ht g hg => ?_, fun h => ?_⟩
      · rw [hs] at hy
        obtain ⟨t0, ht0, ht1⟩ := tt y hy
        rw [ht1] at ht
        have e0 : t = t0 := (Option.some.inj ht).symm
        rw [e0]; exact r'.rho y hy t0 ht0 g hg
      · rw [hs] at h
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
        obtain ⟨t0, -, ht1⟩ := tt y hy
        rw [ht1]; rfl
    have all : (∀ y ∈ s.seen, ∃ y' ∈ a.1.2.seen, y'.2.2.1 = y.2.2.1) ∧
        (∀ y ∈ a.1.2.seen, ∀ t ∈ a.1.2.toss, ∀ g, Agrees a.2 g → g (.inr (.rho t.2.1 (update y.1 G.W.h 0))) = (y.2.1, y.2.2.1)) ∧
        (a.1.2.seen.isSome → a.1.2.toss.isSome) := by
      by_cases hx : ∃ c, x = .seen c
      · obtain ⟨c, rfl⟩ := hx; exact sp c rfl
      · exact frame fun c e => hx ⟨c, e⟩
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e, v', all.2.2, r'.step C' ld v' (shown_mono ld u) w all.1 all.2.1⟩
  · rintro a s U t U' ⟨rfl, -, -, r⟩
    exact off_last (avoids_verdict (fun _ => id) ..) r.off
end Rime.Estimates.Repair.Still.Keygen.Prf
