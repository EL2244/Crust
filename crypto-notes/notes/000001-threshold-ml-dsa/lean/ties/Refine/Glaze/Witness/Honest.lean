import Refine.Glaze.Proof.Honest
import Refine.Glaze.Statement.Gates
/-! # Witnesses for the honest run: a whole session, and a false MAC -/
noncomputable section
namespace Refine.Glaze
open Rust Classical Function
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (read intProduct)
namespace Honest
variable {α β σ : Type}

/-! ## Runs that end -/
def Ends (x : Run α) : Prop := x.run ≠ none
theorem Ends.bind {x : Run α} {f : α → Run β} (h : Ends x) (g : ∀ a, Ends (f a)) : Ends (x >>= f) := by
  unfold Ends at *
  rw [ExceptT.run_bind]
  rcases e : x.run with _ | _ | a
  · exact (h e).elim
  · simp [Bind.bind, Option.bind, pure]
  · exact g a
theorem Ends.pure (a : α) : Ends (pure a : Run α) := nofun
theorem Ends.throw (e : Abort) : Ends (throw e : Run α) := nofun
theorem Ends.except (x : Except Abort α) : Ends (liftM x : Run α) := nofun
theorem Ends.option {x : Option α} (h : x ≠ none) : Ends (liftM x : Run α) := by cases x <;> first | exact (h rfl).elim | nofun
theorem Ends.call (x : Option α) (e : Abort) : Ends (Run.call (some x) e) := nofun
theorem Ends.mapM {f : α → Run β} (h : ∀ a, Ends (f a)) : ∀ l : List α, Ends (l.mapM f)
  | [] => .pure _
  | a :: l => by rw [List.mapM_cons]; exact (h a).bind fun _ => (Ends.mapM h l).bind fun _ => .pure _
theorem Ends.foldlM {f : σ → α → Run σ} (h : ∀ s a, Ends (f s a)) : ∀ (l : List α) s, Ends (l.foldlM f s)
  | [], _ => .pure _
  | a :: l, s => by rw [List.foldlM_cons]; exact (h s a).bind fun _ => Ends.foldlM h l _
theorem Ends.keep {x : Run (α × σ)} (h : Ends x) (s : σ) : Run.keep s x ≠ none := mt Option.map_eq_none_iff.1 h
theorem fold_ends {f : σ → α → Option σ} (h : ∀ s a, f s a ≠ none) : ∀ (l : List α) s, l.foldlM f s ≠ none
  | [], _ => nofun
  | a :: l, s => by
    obtain ⟨t, e⟩ := Option.ne_none_iff_exists'.1 (h s a)
    rw [List.foldlM_cons, e]
    exact fold_ends h l t
theorem draws_same {draw : ℕ → Option (α × ℕ)} {v w} (h : ∀ i, draw i = some (v, i + w)) (n i : ℕ) :
    draws draw n i = some (.replicate n v, i + w * n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [draws, ih, h, List.replicate_succ', Nat.mul_succ, Nat.add_assoc]

/-! ## The outside functions -/
/-- Each byte of each hash is one, the samplers give zeros, and the verifier accepts. -/
def plain : Outside where
  H _ _ _ := 1
  shake _ _ := 1
  fix _ i := some (⟨[], .replicate 257 0, 0, 0⟩, i + 1)
  expand _ _ _ := some ⟨[], [], [], []⟩
  rounded _ := some (.replicate (257 * 257) 0)
  latent _ _ _ _ i := some (⟨0, 0, .replicate 257 0⟩, i + 1)
  nonce _ _ i := some (⟨.replicate 2 0, .replicate 256 0⟩, i + 1)
  padded _ _ := 0
  dithered _ _ i := some (0, i + 1)
  steer _ _ _ := some ⟨(0, 0), [0], [], 0, none⟩
  blockCommit _ _ _ := some (some (.replicate 64 0))
  leaf _ _ _ := some (some (.replicate 1035 0))
  leafDigest _ _ _ _ := .replicate 64 0
  prove _ _ _ _ _ := some (some [])
  verify _ _ := some true
/-- The value of each draw below P. -/
def unit : F := (72340172838076673 % Moulin.P : ℕ)
theorem drawF_plain (l x n i) : drawF (stream plain.H l x) n i = some (.replicate n unit, i + 8 * n) :=
  draws_same (fun j => by
    rw [below, firstKept_first (v := 72340172838076673 % Moulin.P) (by
      rw [show read (stream plain.H l x) j 8 = .replicate 8 1 from rfl]; decide +kernel)]
    rfl) n i
theorem checkPad_ends (pairs me set pool view) : checkPad plain.H pairs me set pool view ≠ none :=
  fold_ends (fun _ _ => by split <;> simp [pairPad, drawF_plain]) _ _
theorem fix_ends (f n i) : draws (plain.fix f) n i ≠ none := by
  rw [draws_same (draw := plain.fix f) (w := 1) fun _ => rfl]; nofun
theorem step_ends (Γ κ) (s : Signer) (c : Call) : s.step plain Γ κ c ≠ none := by
  have via {f : Pool → Step Pool Bytes} (h : ∀ p, f p ≠ none) : s.onPool f ≠ none := by
    unfold Signer.onPool; split <;> simp [h]
  have st (p : Pool) t i b k c x o l y v : p.statement plain Γ t i b k c x o l y v ≠ none := nofun
  cases c with
  | takeCoins | ready => nofun
  | retire | echo | link | settle | reveal => exact via fun _ => (Ends.except _).keep _
  | start m x =>
    show s.start plain Γ κ m x ≠ none
    unfold Signer.start
    split
    · nofun
    · exact Ends.keep (.bind (.bind (.option (fix_ends _ _ _)) fun _ =>
        .bind (.mapM (fun _ => .call _ _) _) fun _ => .bind (.mapM (fun _ => .bind (.call _ _) fun _ => .pure _) _) fun _ => .pure _)
        fun _ => .pure _) _
  | toss =>
    refine via fun p => Ends.keep ?_ _
    unfold Pool.tossed
    split
    · exact .bind (.except _) fun _ => .bind (.option (by simp [linkChallenge, drawF_plain])) fun _ => .pure _
    · exact .throw _
  | check =>
    refine via fun p => Ends.keep ?_ _
    unfold Pool.check
    split
    · exact .bind (.except _) fun _ => .bind (.option (by simp [coefficients, drawF_plain])) fun _ =>
        .bind (.option (checkPad_ends _ _ _ _ _)) fun _ => .pure _
    · exact .throw _
  | commit =>
    refine via fun p => Ends.keep (.bind (.except _) fun _ => .bind (.except _) fun _ => ?_) _
    split
    · exact .bind (.except _) fun _ => .bind (.option (fold_ends (fun _ _ => Option.some_ne_none _) _ _)) fun _ => .pure _
    · exact .throw _
  | score =>
    refine via fun p => Ends.keep (.bind (.except _) fun _ => .bind (.except _) fun _ => ?_) _
    split
    · refine .bind (.except _) fun _ => .bind (.except _) fun _ => .bind (.except _) fun _ =>
        .bind (.foldlM (fun _ _ => ?_) _ _) fun _ => .pure _
      dsimp only
      split
      · exact .pure _
      · exact .bind (.bind (.except _) fun _ => .bind (.option nofun) fun _ => .pure _) fun _ => .pure _
    · exact .throw _
  | prove =>
    refine via fun p => ?_
    unfold Pool.prove
    split
    · nofun
    · exact Ends.keep (.bind (.bind (.except _) fun _ => .bind (.except _) fun _ => .bind (.except _) fun _ => .bind (.call _ _) fun _ =>
        .bind (.option (st _ _ _ _ _ _ _ _ _ _ _)) fun _ => .bind (.call _ _) fun _ => .pure _) fun _ => .pure _) _
  | answer =>
    refine via fun p => ?_
    unfold Pool.answer
    dsimp only
    split_ifs
    · nofun
    · split
      · refine mt Option.map_eq_none_iff.1 (Ends.bind (.except _) fun _ => .bind (.except _) fun _ => .bind (.except _) fun _ =>
          .bind (.foldlM (fun _ _ => ?_) _ _) fun _ => .bind (.except _) fun _ => .pure _)
        split
        · exact .pure _
        · rw [map_eq_pure_bind]
          exact .bind (.bind (.except _) fun _ => .bind (.except _) fun _ => .bind (.except _) fun _ => .bind (.except _) fun _ =>
            .bind (.option (st _ _ _ _ _ _ _ _ _ _ _)) fun _ => .bind (.option nofun) fun _ => .bind (.except _) fun _ => .pure _) fun _ => .pure _
      · nofun
    · nofun

/-! ## Two members, with a steering name or none -/
variable (nm : Option Bytes)
def small : Setting :=
  ⟨2, 2, 1, 1, 10, 1, 1, 0, Moulin.P, 0, 1, 0, [], [], [], [], [], 24, nm.elim 0 fun _ => 1, nm.isSome, (0, 0), nm, 0, 1⟩
def member (i : ℕ) : Key :=
  ⟨i, .replicate 2 0, 1, 0, [[], []], [0, 1], digest plain.H "glaze/pool-group" [[]], [], (1, 0), 1, 2, 1, nm.elim 0 fun _ => 1, (0, 0),
    nm.map fun _ => ([1], [3]), true⟩
def held (coin : ℕ → Coin) (i : ℕ) : Coins := ⟨.replicate 32 0, [0, 1], i, (member nm i).group, 1, (small nm).far, nm, [coin i]⟩
/-- The session with these results and states. -/
def session (coin : ℕ → Coin) (r : ℕ → ℕ → Except Abort Bytes) (s : ℕ → ℕ → Signer) : Session :=
  ⟨.replicate 32 0, [], [0, 1], 1, 0, 0, member nm, held nm coin, fun _ => plain.nonce, fun _ _ => [], r, s⟩
theorem call_congr (coin) {r r' s s'} {n} (hn : n ≤ 11) (h : ∀ m < n, r m = r' m) (i) :
    (session nm coin r s).call (small nm) i n = (session nm coin r' s').call (small nm) i n := by
  have o m (hm : m < n) : (session nm coin r s).out m = (session nm coin r' s').out m := funext fun j => by
    simp only [Session.out, session, h m hm]
  interval_cases n <;> simp only [Session.call, Session.all, Session.sums, Session.sent] <;>
    first | rfl | (rw [o _ (by omega)]; rfl) | (unfold Session.sent; rw [o _ (by omega)]; rfl)
/-- The results and states after n rounds. -/
def played (coin : ℕ → Coin) : ℕ → (ℕ → ℕ → Except Abort Bytes) × (ℕ → ℕ → Signer)
  | 0 => (fun _ _ => .ok [], fun _ i => ⟨some (held nm coin i), none, none⟩)
  | n + 1 =>
    let x := played coin n
    let y i := ((x.2 n i).step plain (small nm) (member nm i) ((session nm coin x.1 x.2).call (small nm) i n)).get
      (Option.ne_none_iff_isSome.1 (step_ends _ _ _ _))
    (update x.1 n fun i => (y i).1, update x.2 (n + 1) fun i => (y i).2)
theorem played_stays (coin) {m n : ℕ} (h : m ≤ n) :
    (∀ j < m, (played nm coin n).1 j = (played nm coin m).1 j) ∧ ∀ j ≤ m, (played nm coin n).2 j = (played nm coin m).2 j := by
  induction h with
  | refl => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | @step n h ih =>
    have h : m ≤ n := h
    exact ⟨fun j hj => (update_of_ne (by omega) _ _).trans (ih.1 j hj), fun j hj => (update_of_ne (by omega) _ _).trans (ih.2 j hj)⟩
def whole (coin : ℕ → Coin) : Session := session nm coin (played nm coin 12).1 (played nm coin 12).2
theorem whole_played (coin) (m) (hm : m ≤ 11) : (whole nm coin).Played plain (small nm) m := fun i _ => by
  show ((played nm coin 12).2 m i).step plain (small nm) (member nm i) ((whole nm coin).call (small nm) i m) =
    some ((played nm coin 12).1 m i, (played nm coin 12).2 (m + 1) i)
  rw [whole, call_congr nm coin (s' := (played nm coin m).2) hm (played_stays nm coin (by omega : m ≤ 12)).1, (played_stays nm coin (by omega : m ≤ 12)).2 m le_rfl,
    (played_stays nm coin (by omega : m + 1 ≤ 12)).1 m (by omega), (played_stays nm coin (by omega : m + 1 ≤ 12)).2 (m + 1) le_rfl]
  simp only [played, update_self]
  exact (Option.some_get _).symm
def wide : Ranges :=
  ⟨fun x => x.a.length = 257 ∧ (∀ v ∈ x.a, |v| < 2 ^ 31) ∧ x.j < 32 ∧ x.j' < 32, fun _ => True,
    fun x => x.g.length = 257 ∧ |x.rho| < 2 ^ 100, fun _ => True⟩
theorem zero_small (e : ℕ) : Small e 0 := fun v hv => by
  obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hv
  simp
theorem whole_prepared (coin) : (whole nm coin).Prepared plain (small nm) wide where
  sizes := by simp [whole, session, small]
  set := by simp [whole, session, small]
  keys i _ := ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, one_pos, (by decide : (1 : ℤ) < q),
    by cases nm <;> simp [Key.Serves, whole, session, member, small, setMask], rfl, rfl, rfl⟩, rfl, rfl⟩
  pairs i hi j hj := by
    simp only [whole, session, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rfl
  coins i _ := ⟨_, rfl, rfl⟩
  held i _ := by
    rw [show (whole nm coin).state 0 = (played nm coin 0).2 0 from (played_stays nm coin (Nat.zero_le 12)).2 0 le_rfl]
    exact ⟨rfl, nofun⟩
  shaped i _ := ⟨by
      rintro _ _ _ ⟨⟩
      exact ⟨List.length_replicate, fun v hv => by rw [List.eq_of_mem_replicate hv]; decide, Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩, fun _ h => h, fun _ _ _ _ _ => trivial,
    by rintro _ - _ ⟨⟩; exact List.length_replicate, by rintro _ _ _ _ _ - - _ ⟨⟩; exact ⟨List.length_replicate, (by decide : |(0 : ℤ)| < 2 ^ 100)⟩, fun _ h => h,
    by
      rintro _ _ _ - _ ⟨⟩
      exact ⟨rfl, fun v hv => List.eq_of_mem_replicate hv ▸ zero_small _, List.length_replicate.trans (show 256 = 1 * 256 from rfl),
        fun v hv => by rw [List.eq_of_mem_replicate hv]; exact (by decide : 0 < 2 ^ 10)⟩, fun _ _ _ _ => trivial, by rintro _ _ _ - _ ⟨⟩; simp,
    by rintro _ _ _ _ ⟨⟩; exact zero_small 1, by rintro _ _ _ _ ⟨⟩; exact List.length_replicate, by rintro _ _ _ _ _ _ ⟨⟩; simp⟩
  wide := ⟨by rintro _ _ _ _ ⟨⟩; exact List.length_replicate, fun _ _ _ _ => List.length_replicate⟩
  complete _ _ _ _ _ _ := nofun
theorem never (coin n i) : ¬ (whole nm coin).Excused plain (small nm) n i := by
  rintro ⟨-, ⟨-, _, -, _, -, h | ⟨_, -, -, h⟩⟩ | ⟨-, _, -, _, -, pick, -, h⟩ | ⟨-, _, -, _, -, _, _, -, _, -, _, -, _, -, h⟩⟩
  · exact Option.some_ne_none _ (Option.some.inj h)
  · exact Option.some_ne_none _ (Option.some.inj h)
  · have : intProduct ((whole nm coin).key i).kappa pick.c = 0 := by
      ext j
      simp [intProduct, whole, session, member]
    rw [this, List.sum_eq_zero fun x hx => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      simp] at h
    exact lt_irrefl (0 : ℤ) h
  · exact Option.some_ne_none _ (Option.some.inj h)
/-- Member 0 holds a MAC of one on mu_1, whose shares sum to zero. -/
def forged (i : ℕ) : Coin := if i = 0 then ⟨0, 0, 1, fun j => if j = 1 then 1 else 0⟩ else default
theorem false_sum (r s p0) : ((session nm forged r s).set.map (share plain (small nm) (session nm forged r s) p0)).sum =
    three (.replicate 12 unit) := by
  have l : (toss plain (small nm) (session nm forged r s) p0).links = [0] := by
    simp only [toss, shares]
    generalize lam plain (small nm) (session nm forged r s) p0 = l
    have z (a b) : Coin.link ⟨0, 0, a, b⟩ l = 0 := funext fun _ => by simp [Coin.link]
    simp [session, held, small, forged, default, z]
  have p (i) : pad plain (small nm) (session nm forged r s) p0 i = checkPad plain.H [[], []] i [0, 1] _ _ := rfl
  unfold share
  simp only [l, p, coefficients, drawF_plain]
  generalize lam plain (small nm) (session nm forged r s) p0 = l
  generalize view plain (small nm) (session nm forged r s) p0 = v
  simp [session, checkPad, pairPad, drawF_plain, checkShare, held, forged, default, Fin.sum_univ_four, List.range_succ]
theorem three_ne : three (.replicate 12 unit) ≠ 0 := by
  rw [Ne, three, map_eq_zero_iff _ (LinearEquiv.injective _)]
  exact fun z => absurd (congrFun z 0) (by decide +kernel)
end Honest
open Honest

theorem Honest.runs (nm) : let S := whole nm fun _ => default
    S.Dealt plain (small nm) wide ∧ (∀ m ≤ 11, S.Played plain (small nm) m ∧ S.Replied m) ∧ ∃ pick, S.Names plain (small nm) pick := by
  have D : (whole nm fun _ => default).Dealt plain (small nm) wide :=
    ⟨whole_prepared _ _, fun k hk => ⟨0, by
      obtain rfl : k = 0 := by simpa [whole, session, small] using hk
      exact ⟨by simp [whole, session, held, default], by simp [whole, session, held, default],
        fun _ => by simp [whole, session, held, default]⟩⟩⟩
  have r0 := fun i hi => ((goesOn D) 0 (by omega) (fun m hm => whole_played _ _ m (by omega)) nofun nofun i hi).resolve_right (never _ _ _ _)
  obtain ⟨_, _, -, -, a8, ho⟩ := (to_reveal D (n := 11) (whole_played _ _) r0).2 (by omega)
  have names : (whole nm fun _ => default).Names plain (small nm) ⟨(0, 0), [0], [], 0, none⟩ :=
    ⟨⟨_, by rw [Session.opened, a8.all]; exact ho, rfl⟩, Int.natCast_nonneg _, by
      rw [show (small nm).level + (small nm).window = Moulin.P from zero_add _]; exact_mod_cast ZMod.val_lt _⟩
  refine ⟨D, fun m hm => ⟨whole_played _ _ m hm, ?_⟩, _, names⟩
  induction m using Nat.strong_induction_on with
  | _ m ih => exact fun i hi => ((goesOn D) m hm (fun j hj => whole_played _ _ j (by omega)) (fun j hj => ih j hj (by omega))
      (fun _ => ⟨_, names⟩) i hi).resolve_right (never _ _ _ _)
theorem wholeRun : WholeRun := let h := runs none; ⟨plain, small none, wide, _, h.1, rfl, h.2⟩
theorem Gates.namedRun : Gates.NamedRun := let h := runs (some [7])
  ⟨plain, small (some [7]), wide, _, h.1, rfl, nofun, rfl, fun _ _ => ⟨_, rfl, nofun⟩, h.2⟩

theorem falseMac : FalseMac := by
  obtain ⟨nm⟩ : Nonempty (Option Bytes) := ⟨none⟩
  have D := whole_prepared nm forged
  have h := whole_played nm forged
  have r0 : (whole nm forged).Replied 0 := fun i hi =>
    let ⟨_, _, a, _⟩ := (round0 D (h 0 (by omega)) hi).resolve_left (never _ _ _ _); ⟨_, a⟩
  obtain ⟨p0, F0, a⟩ := pool_rounds D (h 0 (by omega)) r0
  obtain ⟨r1, a⟩ := a (h 1 (by omega))
  obtain ⟨r2, a⟩ := a (h 2 (by omega))
  obtain ⟨r3, a⟩ := a (h 3 (by omega))
  obtain ⟨r4, -, a⟩ := a (h 4 (by omega))
  obtain ⟨r5, a⟩ := a (h 5 (by omega))
  refine ⟨plain, small nm, wide, _, D, rfl, fun m hm => h m (by omega), fun m hm => by interval_cases m; exacts [r0, r1, r2, r3, r4, r5],
    fun i hi => ?_⟩
  have := a (h 6 (by omega)) i hi
  have ne : ¬ ((whole nm forged).set.map (share plain (small nm) (whole nm forged) p0)).sum = 0 := (false_sum nm _ _ p0).trans_ne three_ne
  rwa [if_neg ne] at this

end Refine.Glaze
