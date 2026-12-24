import RimeCapped.Levers.Proof.Any.Front.StepRevealTabs
/-! # Any T of N: the step Reveal -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open RimeCapped.Any (nearest Tag Masked)
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
open Levers.Front (found)
variable {G : Sharing} {D : Draws G} {a : Rho × Mat} {key : Key G} {b b' h N Q : ℕ} {t : St G} {ω : Hidden G.ρ} {T T' W W' U U' : Table D}
  {g vw : Dig} {u w : Rec G} {S : Signers G} {n : Fin G.ρ.T} {msg mu : Bytes} {live : Fin G.ρ.K → Option G.ρ.Fine}
namespace Reveal

theorem run_tags {i : Party G} (τ : Party G → Tag) : run (each G.N fun l => if l ∈ S.honest.erase i then Code.seal D (.tag vw i l) else pure 0)
    (puts G.N (fun l => sealed (.tag vw i l)) τ U) = .pure (fun l => if l ∈ S.honest.erase i then τ l else 0, puts G.N (fun l => sealed (.tag vw i l)) τ U) :=
  run_each_pure fun l => by
    split_ifs
    · exact run_known (puts_self (c := fun l => sealed (.tag vw i l)) (fun _ _ e => by simpa using e) τ l)
    · rfl
theorem puts_update {m : ℕ} {c : Fin m → Spot G} (v : ∀ j, Val D (c j)) {z : Spot G} (o : Val D z) (hz : ∀ j, z ≠ c j) :
    puts m c v (update T z (some o)) = update (puts m c v T) z (some o) := by
  induction m generalizing T with
  | zero => rfl
  | succ m ih => rw [puts, puts, update_comm (hz 0), ih _ fun j => hz j.succ]
theorem early {k} (s : t.Sane) (hg : t.gid = some g) (hu : t.sessions[h]? = some u) (h3 : u.stage = 3) (hS : u.S = some S) (hn : S.at n = u.i)
    (hl : u.list n = (u.cm, u.cm')) (hk : t.key = some k) (c : ∀ j, (live j).isSome → (u.kept j).isSome) (H : Tabs a b t ω T T')
    (hb : b + 2 + 1 + G.ρ.K * (G.ρ.G * 2) + G.ρ.K + G.N ≤ b') (hQ : b' ≤ Q) (hN : t.count ≤ N)
    (fresh : ∀ vw sds j, sds n = (ω u.run).sd' → T'.rank vw sds j = none) :
    Below (Ends a b' t h u ω) ((2 + (1 + G.ρ.K * (G.ρ.G * 2)) : ℕ) * clash Q N) (Direct.onReveal D a h msg live (t.real ω) u.i (u.fill (ω u.run))).run T
      (stepWith a t T' h u g S n k msg live (pure (ω u.run).sd') (pure (ω u.run).fine)) := by
  rw [fill_three h3 hS, run_real (s := t.real ω) hk, if_pos (by exact c), Nat.cast_add, add_mul, Nat.cast_add, add_mul]
  refine (lockstep H (open_digest _ _) (by omega) hN).bind ?_
  rintro ⟨mu, T₁⟩ ⟨_, T₁'⟩ ⟨rfl, H1, hm, hm'⟩
  refine (lockstep H1 (open_ask not_covered_view3) (by omega) hN).bind ?_
  rintro ⟨vw, W⟩ ⟨_, W'⟩ ⟨rfl, H2, hw, hw'⟩
  have R : Ready a (b + 2 + 1) t ω W W' h u g S n mu live vw := ⟨s, H2, hg, hu, h3, hS, hn, hl, (mem_run_call hw').2⟩
  refine Below.congr ?_ rfl (PMF.pure_bind _ _)
  generalize ho : completes t W' u g S n vw (ω u.run).sd' = o
  refine .early (aims D a t u n mu live o) ?_
  have op : Open t ω (aims D a t u n mu live o) (G.ρ.K * (G.ρ.G * 2)) :=
    ⟨aims_calls fun y => (open_hash (t := t) (ω := ω) y).1, aims_calls (c := 0) fun y => (open_hash y).2⟩
  refine ((lockstep (Q := Q) R.tabs op (by omega) hN).bind ?_).weaken (add_zero _).le
  rintro ⟨aim, U⟩ ⟨_, U'⟩ ⟨rfl, H3, hr, hr'⟩
  have fr (l y) : U.high g l y = W.high g l y :=
    run_frame (o := (·.isRight)) (aims_calls (c := 0) fun _ => .call_zero rfl 0) _ hr (cell (.high g l y)) rfl
  have none' (x) (e : o = some x) (j) : U'.rank vw (fun m => (x m).1) j = none := by
    have o0 : (x n).1 = (ω u.run).sd' := by
      have := ho.trans e; unfold completes at this
      split at this
      exacts [congrArg Prod.fst (found_some this).1, nomatch this]
    exact (run_frame (o := isRank) (aims_calls (c := 0) fun _ => .call_zero rfl 0) _ hr' (cell (.rank vw _ j)) rfl).trans
      ((run_frame (o := isRank) (.call_zero rfl 0) _ hw' (cell (.rank vw _ j)) rfl).trans
        ((run_frame (o := isRank) (.digest (k := 0) (fun _ => .call_zero rfl 0) _ _) _ hm' (cell (.rank vw _ j)) rfl).trans (fresh vw _ j o0)))
  have none (x) (e : o = some x) (j) : U (cell (.rank vw (fun m => (x m).1) j)) = none := (H3.same _ not_covered_rank).trans (none' x e j)
  have fin (ns : Fin G.ρ.K → Fin G.ρ.k) : Below (Ends a b' t h u ω) 0
      ((each G.N fun l => if l ∈ S.honest.erase u.i then Code.seal D (.tag vw u.i l) else pure 0) >>= fun τ => pure (some (((u.made (ω u.run)).sd', τ),
        { (t.real ω).put h u.i (.revealed ⟨⟨{ u.seen (ω u.run) S with vw := vw }, u.lows, u.kept⟩, mu, live⟩) (t.books u.i) with approved := msg :: t.approved })))
      (ranked U vw o ns) ((pure (ω u.run).fine : PMF _).bind fun spare => (each G.N fun _ => unif Tag).bind fun τ =>
        pure (revealed a t U' h u g S msg mu live vw (ω u.run).sd' o (fun j => (aim j).bind (· (ns j))) ns spare τ)) := by
    obtain ⟨H4, g4, g4', f4, rk⟩ : Tabs a (b + 2 + 1 + G.ρ.K * (G.ρ.G * 2) + G.ρ.K) t ω (ranked U vw o ns) (ranked U' vw o ns) ∧ Grows U (ranked U vw o ns) ∧
        Grows U' (ranked U' vw o ns) ∧ (∀ l y, (ranked U vw o ns).high g l y = U.high g l y) ∧
        ∀ x, o = some x → ∀ j, (ranked U' vw o ns).rank vw (fun m => (x m).1) j = some (ns j) := by
      rcases o with _ | x
      · exact ⟨H3.mono le_self_add, .refl _, .refl _, fun _ _ => rfl, nofun⟩
      refine ⟨⟨H3.toBase.puts_open (rank_inj vw _) (fun _ => not_covered_rank) (none x rfl) ns fun _ => rfl, fun g' c =>
        (H3.guards g' c).puts (c := fun j => .rank vw (fun m => (x m).1) j) ns fun _ _ _ => ⟨nofun, nofun⟩,
        H3.seals.puts (c := fun j => .rank vw (fun m => (x m).1) j) ns⟩, .puts (none x rfl) ns, .puts (none' x rfl) ns,
        fun _ _ => puts_other _ nofun, ?_⟩
      rintro _ ⟨⟩ j; exact puts_self (rank_inj vw _) ns j
    refine Below.congr ?_ rfl (PMF.pure_bind _ _)
    refine Below.puts (c := fun l => sealed (.tag vw u.i l)) (fun _ _ e => by simpa using e) (fun l => (H4.seals.tags ..).trans (R.no_tag l))
      (unif Tag) (fun _ v => v) (fun _ => (PMF.map_id _).symm) fun τ => ?_
    have aft := (R.after (msg := msg) hk ((mem_digest hm).grows (mem_run_call hw).1) H4 τ ho ((run_grows _ _ _ hr).trans g4) ((run_grows _ _ _ hr').trans g4')
      (fun l y => (f4 l y).trans (fr l y)) (fun j x S' v J e h1 h2 h3 h4 h5 => let ⟨hs, c1, c2⟩ := mem_aims _ hr' j x S' v J e h1 h2 h3 h4 h5
        ⟨hs, fun m => (c1 m).grows g4', c2⟩) rk U' _ rfl).mono hb
    have tab : (revealed a t U' h u g S msg mu live vw (ω u.run).sd' o (fun j => (aim j).bind (· (ns j))) ns (ω u.run).fine τ).2 =
        update (ranked U' vw o ns) (cell (.high g u.i (ω u.run).sd')) (some (u.cm', some (highPads a.2 u.sent u.y (u.fines (ω u.run).fine)))) := by
      rcases o with _ | x
      · rfl
      · exact puts_update _ _ fun _ e => by cases e
    refine (Below.pure (And.intro ?_ (by rw [tab]; exact aft))).congr (by rw [run_bind, run_tags, PMF.pure_bind]) rfl
    have e := real_put' (t := t) (h := h) (ω := ω) (u.revealed mu live vw (ω u.run).sd' (ω u.run).fine)
    rw [fill_four (u := u.revealed mu live vw (ω u.run).sd' (ω u.run).fine) (S := S) rfl hS, Rec.seen, show (u.revealed mu live vw (ω u.run).sd' (ω u.run).fine).run = u.run from rfl, R.made] at e
    refine congrArg some (Prod.ext (Prod.ext ?_ rfl) (congrArg (fun s : State G => { s with approved := msg :: t.approved }) e))
    exact if_pos (R.passed ▸ by decide)
  rcases o with _ | x
  · exact (Below.right _ (e := fun _ => 0) fun ns _ => fin ns).weaken (by simp)
  · exact Below.puts (rank_inj vw _) (none x rfl) (residue G.ρ.k) (fun _ v => v) (fun _ => (PMF.map_id _).symm) fin
end Reveal

theorem step_reveal (h msg live) : StepAt D a key (.reveal h msg live) := by
  intro t T' b Q N s hQ hN
  have hc : cost (G := G) (.reveal h msg live) = G.N + 2 * G.ρ.K + 5 + G.ρ.K * (G.ρ.G * 2) := rfl
  refine matches_some fun ⟨_, _, H₀⟩ => ?_
  have size : Tab.size T' ≤ Q := H₀.size'.trans (by exact_mod_cast le_self_add.trans hQ)
  rw [hc] at hQ ⊢
  refine matches_take s h 3 (Direct.onReveal D a h msg live) (fun u g => reveal a t T' h u g msg live) le_self_add
    (fun _ _ v c => by cases v <;> first | rfl | simp [number] at c) fun u g hu h3 _ hg => ?_
  have w := s.well u (List.mem_of_getElem? hu)
  obtain ⟨S, n, hS, hn, hl⟩ := w.listed (by have := w.stage; omega)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (s.keyed (by simp [hg]))
  rw [Reveal.mid_eq hS hn hk]
  split_ifs with c
  · refine ⟨All.bind fun _ => All.bind fun _ => All.bind fun _ => All.bind fun _ => All.bind fun _ => All.bind fun _ => All.bind fun _ => All.pure fun _ e => ?_,
      _, fun ω => ind (Old T' ([] : List Unit) (Reveal.seedAt n) (fun _ => 0) (ω u.run).sd') + _, fun ω T H => .unless _ fun new =>
        Reveal.early s hg hu h3 hS hn hl hk c H (by omega) hQ (le_self_add.trans hN) fun vw sds j q => Old.none new (congrArg some q),
      fun Φ hΦ => (Reveal.late s.shape hu Φ hΦ).le, ?_⟩
    · cases e; rfl
    · rw [mean_add_const, Levers.Mid.redraw_reveal (s.shape.lt u (St.mem_all (List.mem_of_getElem? hu)))]
      simp only [update_self, mean_const]
      have old := mean_old (N := 0) size (l := ([] : List Unit)) le_rfl (Reveal.seedAt n) fun _ => (0 : Seed)
      rw [card_Seed, Nat.cast_zero, add_zero] at old
      refine le_trans ?_ le_self_add
      rw [add_comm]
      refine add_le_add (mul_le_mul' (Nat.cast_le.2 (by omega)) le_add_self) (old.trans ?_)
      simp only [Move.isOracle, Bool.not_false, Bool.toNat_true, Nat.cast_one, one_mul, stale]
      exact le_trans (ENNReal.div_le_div_right (le_mul_of_one_le_left' (by norm_num)) _) le_self_add
  · exact meets_fail hu le_self_add (fun ω => by rw [fill_three h3 hS, Reveal.run_real (s := t.real ω) hk, if_neg (by exact c)]) rfl
end RimeCapped.Levers.Any.Middle
