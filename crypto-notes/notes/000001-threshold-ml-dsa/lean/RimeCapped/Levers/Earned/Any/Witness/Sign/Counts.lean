import RimeCapped.Levers.Earned.Any.Witness.Sign.Run
import RimeCapped.Levers.Earned.Any.Witness.Rows
import RimeCapped.Levers.Earned.Any.Witness.Admit
import RimeCapped.Levers.Earned.Witness.Sign
/-! # The counts of the caller, and row 5 -/
noncomputable section
namespace RimeCapped.Levers.Any.Wit.Earns
open Classical Finset Function Real Common Levers.Row RimeCapped.Wit
open Earned.AnySet.Wit (next warm relay relayed later)
open Levers.Wit.Earns (ob lift lb nb oeach)
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball
variable {G : Sharing} {α β : Type} {D : Draws G} {P : Plan G} {m k : ℕ} {a : Rho × Mat} {key : Key G} {s : State G}

theorem ask1 (z) : (Code.ask D z).Calls (fun _ => true) 1 := .call_one _
theorem hash1 (z) : (Code.hash D z).Calls (fun _ => true) 1 := .call_one _
theorem keyed1 (z) : (Code.keyed D z).Calls (fun _ => true) 1 := .call_one _
theorem tag2 (vw i l) : (Code.tag D vw i l).Calls (fun _ => true) 2 := Prog.Calls.bind (a := 1) (b := 1) (ask1 _) fun _ => keyed1 _
theorem ask1' (z) : (ask D z).Calls (fun _ => true) 1 := .call_one _
theorem hash1' (z) : (hash D z).Calls (fun _ => true) 1 := .call_one _
/-- The most calls of a party's code in one request. -/
def most (G : Sharing) : ℕ := G.ρ.T + 2 * G.N + (2 * G.ρ.G + 2) * G.ρ.K + 8
theorem took {h} {f : Party G → Session G → Step D (β × State G)} (e : ∀ i u, (f i u).run.Calls (fun _ => true) m) : (s.take D h f).Calls (fun _ => true) m := by
  rw [State.take]; cases s.sessions[h]?
  exacts [trivial, (e _ _).map]
theorem commit_calls (i) : (inside D a key (.commit i) s).Calls (fun _ => true) (most G) := by
  rw [inside]; cases s.gid
  · trivial
  refine Prog.Calls.map (Prog.Calls.mono (lb (.sample _ 0) fun _ => lb (ask1 _) fun _ => lb (keyed1 _) fun _ => lb (.each fun _ => (ask1 _).map) fun _ => nb fun _ =>
    lb (ask1 _) fun ⟨_, _⟩ => lb (ask1 _) fun ⟨_, _⟩ => lb (k := 0) (ask1 _) fun ⟨_, _⟩ => nb fun _ => nb fun _ => by trivial) ?_)
  unfold most; nlinarith
theorem open_calls (h F S list sums) : (inside D a key (.open h F S list sums) s).Calls (fun _ => true) (most G) := by
  show (answer D a key (.open ..) s).Calls _ _
  rw [answer]
  refine took fun _ v => ?_
  cases v <;> try trivial
  exact Prog.Calls.mono (nb fun _ => nb fun _ => ob (k := 0) (nb fun _ => lb (ask1 _) fun _ => lb (k := 0) (ask1 _) fun _ => by trivial) fun _ => by trivial) (by unfold most; omega)
theorem refine_calls (h sds es) : (inside D a key (.refine h sds es) s).Calls (fun _ => true) (most G) := by
  show (answer D a key (.refine ..) s).Calls _ _
  rw [answer]
  refine took fun _ v => ?_
  cases v <;> try trivial
  refine Prog.Calls.mono (nb fun _ => ob (m := G.ρ.T * 1 + (G.ρ.K * 2 + 1)) (k := 0) ?_ fun _ => by trivial) (by unfold most; nlinarith)
  rw [Any.refine]
  refine ob (oeach fun _ => lb (k := 0) (ask1 _) fun _ => nb fun _ => by trivial) fun _ => lb (m := G.ρ.K * 2) (k := 1) (.each fun _ => ?_) fun _ =>
    lb (k := 0) (ask1 _) fun _ => by trivial
  refine nb fun _ => ?_
  refine lb (k := 1) (ask1 _) fun _ => ?_
  generalize offer _ _ _ _ = v
  refine nb fun _ => ?_
  exact lb (k := 0) (ask1 _) fun _ => nb fun _ => by trivial
theorem reveal_calls (h msg live) : (inside D a key (.reveal h msg live) s).Calls (fun _ => true) (most G) := by
  show (answer D a key (.reveal ..) s).Calls _ _
  rw [answer]
  refine took fun _ v => ?_
  cases v <;> try trivial
  exact Prog.Calls.mono (nb fun _ => ob (k := 0) (nb fun _ => lb (.digest hash1 _ _) fun _ => lb (ask1 _) fun _ =>
    lb (k := 0) (.each fun _ => .ite (tag2 ..) trivial) fun _ => by trivial) fun _ => by trivial) (by unfold most; omega)
theorem sign_calls (h sds tags) : (inside D a key (.sign h sds tags) s).Calls (fun _ => true) (most G) := by
  show (answer D a key (.sign ..) s).Calls _ _
  rw [answer]
  refine took fun i v => ?_
  cases v <;> try trivial
  refine Prog.Calls.mono (nb fun _ => ob (k := 0) (ob (oeach fun _ => lb (k := 0) (ask1 _) fun _ => nb fun _ => by trivial) fun _ =>
    ob (m := G.N * 2 + 0) (ob (f := fun _ => pure ()) (oeach fun l => ?_) fun _ => by trivial) fun _ => lift (.each fun _ =>
    nb fun _ => nb fun _ => lb (.each fun _ => Prog.Calls.challengeOf hash1 _ _) fun _ => lb (ask1 _) fun _ => nb fun _ =>
      lb (k := 0) (ask1 _) fun _ => nb fun _ => by trivial)) fun _ => by trivial) ?_
  · split_ifs
    exacts [lb (k := 0) (tag2 ..) fun _ => by trivial, trivial]
  unfold most; nlinarith
theorem respond_calls (h j) : (inside D a key (.respond h j) s).Calls (fun _ => true) (most G) := by
  show (answer D a key (.respond ..) s).Calls _ _
  rw [answer]
  refine took fun i v => ?_
  cases v <;> try trivial
  have masked {u r} : (respond D i key u j r).Calls (fun _ => true) (1 + (G.N * 1 + 0)) := by
    refine (ask1 _).bind fun _ => Prog.Calls.bind (.each fun _ => ?_) fun _ => trivial
    split_ifs
    exacts [keyed1 _, trivial]
  exact Prog.Calls.mono (nb fun _ => nb fun _ => lb (k := 0) masked
    fun _ => by trivial) (by unfold most; omega)
theorem round_calls {β : Type} {r : Fin G.ρ.T → Move G} {c : ∀ n, (r n).Reply D → β} (h : ∀ n s, (inside D P.a P.shown (r n) s).Calls (fun _ => true) (most G)) (s) :
    ((each _ fun n => c n <$> send D P n (r n) : Crew D _) s).Calls (fun _ => true) (G.ρ.T * most G) := by
  have one (n s) : (send D P n (r n) s).Calls (fun _ => true) (most G) :=
    .ite ((Prog.Calls.via (k := 1) (fun
      | .inl _ => hash1' _ | .inr (.inl _) => ask1' _ | .inr (.inr (.own ..)) => .sample _ _ | .inr (.inr (.tag ..)) | .inr (.inr (.mask ..)) => trivial) (h n s)).mono
        (Nat.one_mul _).le) (((Prog.Calls.call_one _).mono (by unfold most; omega)).map)
  suffices H : ∀ n (e : Fin n → Fin G.ρ.T) s, ((each n fun z => c (e z) <$> send D P (e z) (r (e z)) : Crew D _) s).Calls (fun _ => true) (n * most G) from H _ id s
  intro n e s
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    exact ((one _ s).bind (b := 0) fun _ => by trivial).bind_le (fun z => (ih (fun z => e z.succ) z.2).bind (b := 0) fun _ => by trivial) (by rw [Nat.succ_mul]; omega)
/-- The code p makes at most n calls, from all states. -/
def Within (p : OptionT (Crew D) α) (n : ℕ) : Prop := ∀ s, (p.run s).Calls (fun _ => true) n
theorem Within.bind {p : OptionT (Crew D) α} {f : α → OptionT (Crew D) β} (h : Within p m) (h' : ∀ a, Within (f a) k) : Within (p >>= f) (m + k) := fun s => by
  rw [OptionT.run_bind]
  exact (h s).bind fun ⟨r, s'⟩ => by cases r; exacts [trivial, h' _ s']
theorem Within.mono {p : OptionT (Crew D) α} (h : Within p m) (l : m ≤ k) : Within p k := fun s => (h s).mono l
theorem Within.crew {p : Crew D α} (h : ∀ s, (p s).Calls (fun _ => true) m) : Within (liftM p : OptionT (Crew D) α) m := fun s => (h s).bind (b := 0) fun _ => by trivial
theorem Within.reads {p : Lead D α} (h : p.Calls (fun _ => true) m) : Within (liftM p : OptionT (Crew D) α) m := .crew (p := liftM p) fun _ => h.bind (b := 0) fun _ => by trivial
theorem Within.need (v : Option α) : Within (need v : OptionT (Crew D) α) 0 := fun _ => by trivial
theorem Within.pure (v : α) : Within (pure v : OptionT (Crew D) α) 0 := fun _ => by trivial
theorem Within.all [Inhabited α] {p : Fin G.ρ.T → Crew D (Option α)} (h : ∀ s, ((each _ p : Crew D _) s).Calls (fun _ => true) m) : Within (all D p) m :=
  (Within.crew h).bind fun _ => .need _
theorem rounds {r : Fin G.ρ.T → Move G} {f : Fin G.ρ.T → Crew D α} {c : ∀ n, (r n).Reply D → α} (e : ∀ n, f n = c n <$> send D P n (r n))
    (h : ∀ n s, (inside D P.a P.shown (r n) s).Calls (fun _ => true) (most G)) (s) : ((each _ f : Crew D _) s).Calls (fun _ => true) (G.ρ.T * most G) :=
  funext e ▸ round_calls h s
theorem viewed_calls (r) : (viewed D P r).Calls (fun _ => true) 2 := by
  rw [viewed]; exact Prog.Calls.bind (a := 1) (b := 1) (ask1' _) fun fd => ask1' (.view P.gid fd P.S r.list r.sums)
theorem placed_calls (r j) : (placed D P r j).run.Calls (fun _ => true) (G.ρ.T + 3) := by
  rw [placed]
  refine Prog.Calls.mono (ob (k := 3) (oeach fun _ => lb (k := 0) (ask1' _) fun _ => by trivial) fun _ => ?_) (by omega)
  refine lb (m := 2) (k := 1) (viewed_calls _) fun _ => ?_
  exact lb (k := 0) (ask1' _) fun _ => trivial
theorem aimed_calls (r mu j) : (aimed D P r mu j).run.Calls (fun _ => true) (3 * G.ρ.T + 2 * G.ρ.G + 8) := by
  rw [aimed]
  refine Prog.Calls.mono (nb fun _ => ob (k := G.ρ.T * 1 + (G.ρ.T * 1 + (G.ρ.G * (2 * 1) + (2 + (1 + (1 + 1)))))) (placed_calls _ _) fun _ => ?_) (by omega)
  generalize offer _ _ _ _ = v
  exact nb fun _ => nb fun _ => ob (oeach fun _ => lb (k := 0) (ask1' _) fun _ => by trivial) fun _ =>
    ob (oeach fun _ => lb (k := 0) (ask1' _) fun _ => by trivial) fun _ => lb (.each fun _ => (Prog.Calls.challengeOf hash1' _ _).map) fun _ =>
      lb (viewed_calls _) fun _ => lb (ask1' _) fun _ => lb (ask1' _) fun _ => lb (k := 0) (ask1' _) fun _ => nb fun _ => by trivial
theorem reveals_calls (msg) : Within (reveals D P msg) (4 * (G.ρ.T * most G) + G.ρ.K * (G.ρ.T + 3)) :=
  Within.mono (.bind (.all (rounds (fun _ => (id_map _).symm) fun _ _ => commit_calls _)) fun _ => .bind (.all (rounds (fun _ => (id_map _).symm) fun _ _ => open_calls ..)) fun _ =>
    .bind (.reads (.each fun _ => placed_calls _ _)) fun _ => .bind (.all (rounds (fun _ => (id_map _).symm) fun _ _ => refine_calls ..)) fun _ =>
    .bind (.all (rounds (fun _ => (id_map _).symm) fun _ _ => reveal_calls ..)) fun _ => .pure _) (by omega)
theorem session_calls (msg) : Within (session D P 55 msg) (6 * (G.ρ.T * most G) + G.ρ.K * (G.ρ.T + 3) + (3 * G.ρ.T + 2 * G.ρ.G + 8) + 4) :=
  Within.mono (.bind (.bind (reveals_calls msg) fun _ => .bind (.crew (rounds (fun _ => (id_map _).symm) fun _ _ => sign_calls ..)) fun _ => .bind (.need _) fun _ =>
    .bind (.need _) fun _ => .bind (.all (rounds (fun _ => (id_map _).symm) fun _ _ => respond_calls ..)) fun _ => .pure _) fun ⟨_, _, _⟩ =>
    .bind (.reads (.digest hash1' _ _)) fun _ => .bind (.reads (aimed_calls _ _ _)) fun _ => .bind (.need _) fun ⟨_, _⟩ =>
    .bind (.reads (.challengeOf hash1' _ _)) fun ⟨_, _⟩ => .bind (.need _) fun _ => .pure _) (by omega)
theorem warm_calls (msg n) : (warm D P msg n).Calls (fun _ => true) (n * (4 * (G.ρ.T * most G) + G.ρ.K * (G.ρ.T + 3))) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ih.bind_le (fun _ => (reveals_calls msg _).bind (b := 0) fun _ => trivial) (Nat.succ_mul ..).ge
/-- The most calls of the caller later. -/
def calls (G : Sharing) : ℕ := 18 * (G.ρ.T * most G) + 4 * (G.ρ.K * (G.ρ.T + 3)) + (3 * G.ρ.T + 2 * G.ρ.G + 8) + 10
theorem later_calls {gid F S msg msg'} (x) : (later D gid F S msg msg' x).Calls (fun _ => true) (calls G) := by
  refine Prog.Calls.mono (Prog.Calls.bind (Prog.Calls.bind ((Prog.Calls.call_one _).bind fun _ => (Prog.Calls.call_one _).bind (b := 0) fun _ => trivial) fun _ =>
    (warm_calls msg 3).bind fun _ => (session_calls msg _).map) fun _ =>
      .ite trivial ((Prog.Calls.digest hash1' _ _).bind fun _ => (Prog.Calls.challengeOf hash1' _ _).bind (b := 0) fun _ => by trivial)) ?_
  unfold calls; omega
theorem relayed_calls {o : Earned.AnySet.Request G Unit → Bool} (hb : ∀ u m, (o (.base u m)).toNat ≤ k) (hr : ∀ u h js, (o (.respond u h js)).toNat ≤ k) {i₀} {𝒜 : Adversary D}
    (h : ∀ x, (𝒜 x).Calls (fun _ => true) m) (x) {n} (le : k * m ≤ n) : Law.Calls o (relayed D i₀ 𝒜 x) n :=
  ((Prog.Calls.serve (k := k) (fun z _ => by
    cases z <;> first
      | exact ((Prog.Calls.call _).mono ((hb _ _).trans (Nat.mul_one k).ge)).map
      | exact ((Prog.Calls.call _).mono ((hr _ _ _).trans (Nat.mul_one k).ge)).map) (h x) _).map.mono le).law

open Earned.AnySet Earned.AnySet.Wit in
theorem rows_both : ∀ r ∈ Earned.AnySet.rows, ∀ (t : Earned.AnySet.Programs r) C F, (∀ e, size (t.off ((0, 0), 0) F e 0) < 524288 - 196) →
    ∃ D : Draws (r.sharing (Earned.AnySet.Wit.widest t) C), D.Near (r.choice (1 / 2 ^ 60) 0) ∧ ∀ i₀ gid S msg, 0 < Earned.AnySet.Wit.signs r.price D i₀ 3 gid F S msg ∧
      ∀ msg' ≠ msg, 0 < plainChance r.price D .approval (relayed D i₀ (later D gid F S msg msg')) := fun r hr t C f short => by
  have plain : ∀ r ∈ Earned.AnySet.rows, r.m ≤ 34 ∧ 4 * r.K ≤ 2 ^ 44 ∧ 0 < 2 ^ 44 / r.D ∧ r.lm ≤ 2 ^ 16 ∧ (r.ng.toPNat' : ℕ) ≤ r.nl ∧ r.D ≤ min r.C (3 * r.K) := by decide
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := plain r hr
  have F := (Earned.AnySet.Rows.rowsFit r hr _ (Earned.AnySet.Wit.widest_sound t)).1 C (1 / 2 ^ 60) 0
  obtain ⟨I, e, k⟩ := Levers.Wit.places_first (ρ := r.row (Earned.AnySet.Wit.widest t)) (p0.trans (by norm_num)) (o := 0) (x := 0)
    (keys := fun p => ⟨p.modNat, p.modNat.2.trans (by norm_num)⟩) (fun _ => rfl) (by simp [Earned.Ints.edge]) fun p => by
    rw [Pi.zero_apply, Pi.zero_apply, ZMod.val_zero, zero_add, zero_add, Nat.div_eq_of_lt (Nat.div_lt_self
      (dA_pos (divides ((Dvd.intro _ rfl).trans F.row.1.sizes.2.2.2.1) F.row.1.sizes.2.2.2.2) p) one_lt_two), Nat.cast_zero]
  have fit : (r.row (Earned.AnySet.Wit.widest t)).Fits (Levers.Wit.flat + (r.row (Earned.AnySet.Wit.widest t)).fixed) := (Earned.AnySet.Wit.fits_widest t _).2 ⟨fun i h => by
    obtain rfl : i = 0 := by simpa using h
    exact (show Levers.Wit.flat 0 + 1 = 1 by decide +kernel), Levers.Wit.flat_ball⟩
  obtain ⟨o, ho⟩ := sample_onto Levers.Wit.flat_ball
  refine zero_signs F rfl (by simp [Earned.AnySet.Ints.choice, Earned.Ints.choice]; positivity) (by simp [Earned.AnySet.Ints.choice, Earned.Ints.choice])
    (by simp [Earned.AnySet.Ints.choice, Earned.Ints.choice]) (by simp [Earned.AnySet.Ints.choice, Earned.Ints.choice]) ?_ (y := (I, Levers.Wit.flat))
    (mem_filter.2 ⟨Levers.Wit.flat_ball, fit⟩) (Earned.AnySet.Wit.widest_check t _) (o := o) (by norm_num) e (ho ▸ fit) ?_ p4
    (Levers.Wit.Earns.moves_zero (r := r.toInts) ⟨t.off, t.rate, t.sets, fun _ => False, fun _ _ => False, fun _ _ => False⟩ I) short
    (fun b hb => ⟨le_trans (show b.att + r.K ≤ 4 * r.K from by have : b.att ≤ 3 * r.K := hb; omega) p1, Earned.holds rfl rfl le_rfl le_rfl _ _⟩) p2 rfl (show 1 ≤ 4 by decide) p5
  · have : (r.lm : ℝ) / 2 ^ 16 ≤ 1 := (div_le_one (by norm_num)).2 (by exact_mod_cast p3)
    refine le_trans (show (1 / 2 ^ 57 : ℝ) ≤ (exp 1)⁻¹ from ?_) (inv_anti₀ (exp_pos _) (exp_le_exp.2 this))
    rw [one_div]; exact inv_anti₀ (exp_pos _) (by linarith [exp_one_lt_d9])
  · rw [ho]
    exact (add_sub_cancel_right Levers.Wit.flat _).symm ▸ Earned.AnySet.Wit.rowsAdmit r hr t I fun p hp => ((k p).1 hp).2.trans_le p0
theorem rowsSign : Earned.AnySet.Wit.RowsSign := fun r hr t C f short => (rows_both r hr t C f short).imp fun _ h => ⟨h.1, fun i gid S msg => (h.2 i gid S msg).1⟩
theorem rowsPinned : Earned.AnySet.Wit.RowsPinned := fun r hr t C f short => (rows_both r hr t C f short).imp fun D h => ⟨h.1, fun i gid S msg msg' other => by
  have n : ∀ r ∈ Earned.AnySet.rows, 1 * (18 * (r.T * (r.T + 2 * r.shape.N + (2 * r.nl + 2) * r.K + 8)) + 4 * (r.K * (r.T + 3)) + (3 * r.T + 2 * r.nl + 8) + 10) ≤ 2 ^ 30 ∧
    r.K * 2 ^ 30 ≤ 2 ^ 44 ∧ 2 ^ 30 + (2 * r.shape.N + (2 * r.nl + 2) * r.K + 8) * (4 * 2 ^ 30 + 1) ≤ 2 ^ 128 := by decide
  have c (o z) : Law.Calls o (relayed D i (later D gid f S msg msg') z) (2 ^ 30) :=
    relayed_calls (o := o) (fun _ _ => Bool.toNat_le _) (fun _ _ _ => Bool.toNat_le _) later_calls z (n r hr).1
  have c₀ (z) : Law.Calls Earned.AnySet.Request.isCopy (relayed D i (later D gid f S msg msg') z) 0 :=
    relayed_calls (k := 0) (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) later_calls z (Nat.zero_mul _).le
  exact ⟨⟨fun z => ⟨c _ z, c _ z⟩, fun z => ⟨fun _ => c _ z, c₀ z⟩, (n r hr).2⟩,
    (h.2 i gid S msg).2 msg' other⟩⟩
end RimeCapped.Levers.Any.Wit.Earns
