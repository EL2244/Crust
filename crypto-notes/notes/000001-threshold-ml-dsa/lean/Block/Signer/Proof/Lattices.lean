import Block.Signer.Proof.Ends
import Common.Hops.Proof.Logged
import Shared.Games.Ring.Code
import Moulin.Proof.Chain.TopNum
/-! # From a win against the simulator to MLWE and SelfTargetMSIS, and from messages to their digests -/
noncomputable section
namespace BlockSigner
open Common Moulin Classical Function
open IdealSigner (Oracle Run Stage Attempt wide Output ValidKey Fresh Table Code width Instance fixed_digest fixed_verify val_via
  modq_shift okAt muAt fixed_ok fixed_mu pure_le up aside_up Side simLaw real fixed_balls lazy_mul Written write_ne digest_length calls_read
  left random_law rom_pr aside_then lazy_aside pure_true rom_map length_pk Fixed plainH seenH read_at seen_free ok_iff mu_eq fixed_left ok_free
  pkOf Rare rare_of Log Met logs check fixed_check watched mark law_flat)
variable [S : Setting]
set_option linter.unusedSectionVars false
open Common.Hop (chance_on lazy_le fixed_bind fixed_pure avg_le_avg fixed_run bind_true fixed_map Seen calls_one calls_add spends_of leaves_true leaves_bind)
open Shared.Gauss.Four (ends_serve ends_map ends_any last_le)
open Shared.Gauss.Core (muOf highOf leaves_ite leaves_any' leaves_weaken)
open Shared.Gauss.Share (leaves_logger)
open scoped ENNReal
attribute [local irreducible] ranked moved firstPassing
set_option exponentiation.threshold 6000

theorem verdict_eq (k) (A : Adversary) : World.rom.Pr (do
    let a ← World.rom.matrix; let t ← sample (k a.2); (reduction S.D S.R S.C lastVerdict).run A (a, t)) = (sim k verdict).chance A := by
  have := solver_chance k lastVerdict (fun _ b => pure b) A
  refine Eq.trans (congrArg World.rom.Pr (congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _)
    (funext fun t => (bind_pure ((reduction S.D S.R S.C lastVerdict).run A (a, t))).symm)))) (this.trans (congrArg (fun l => (sim k l).chance A) (funext fun o => funext fun u => ?_)))
  simp only [lastVerdict, verdict, bind_map_left]
  exact (congrArg _ (funext fun b => by cases b <;> simp [left])).trans (bind_pure _)
theorem mlwe_eq (A : Adversary) : (World.rom.mlwe65 fun a t => (reduction S.D S.R S.C lastVerdict).run A (a, t)) =
    (sim real verdict).chance A - (sim (fun _ => unif _) verdict).chance A :=
  congrArg₂ _ ((rom_map Stock.key (fun a => image a.2) fun a t => (reduction S.D S.R S.C lastVerdict).run A (a, t)).trans (verdict_eq real A))
    (verdict_eq (fun _ => unif _) A)
def solved (o : Output) (u : Held) : Code Bool :=
  lastTarget o u.1.1 u.2 >>= fun b => left ((fun b : Prop => decide b) <$> check u.1.1 b)
theorem solved_eq (A : Adversary) : (World.rom.stmsis65 fun a t => (reduction S.D S.R S.C lastTarget).run A (a, t)) =
    (sim (fun _ => unif _) solved).chance A := solver_chance (fun _ => unif _) lastTarget check A
def keyed (_ : Output) (u : Held) : Code Bool := pure (decide (∃ x, ValidKey u.1.1.1.2 u.1.1.2 x))
theorem keyed_le (A : Adversary) : (sim (fun _ => unif _) keyed).chance A ≤ Moulin.Proof.Chain.eKey := by
  have k : 0 ≤ Moulin.Proof.Chain.eKey := by unfold Moulin.Proof.Chain.eKey; positivity
  rw [sim, chance_on, ← ENNReal.toReal_ofReal k]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
  have := lazy_le simLaw (Hop.play (simStart fun _ => unif _) (simHost) keyed A) (pure false) (pure false) 0
    (.ofReal Moulin.Proof.Chain.eKey) fun g => ?_
  · simpa [lazy_pure] using this
  refine le_add_left ?_
  simp only [Moulin.Proof.OneKey.fixed_play, simStart, fixed_bind, Shared.Games.Lifted.fixed_sample', Shared.Gauss.Core.avg_bind', fixed_pure, avg_pure]
  refine le_of_le_of_eq (avg_le_avg fun a _ => le_trans (avg_le_avg fun t _ => ?_) (Moulin.Proof.Chain.few_keys a.2)) (Shared.Gauss.Core.avg_const ..)
  refine le_of_le_of_eq (avg_le_avg fun sd _ => ?_) (Shared.Gauss.Core.avg_const ..)
  rw [← fixed_run, fixed_bind, bind_true]
  refine le_of_le_of_eq (avg_le_avg fun r hr => ?_) (Shared.Gauss.Core.avg_const ..)
  have : r.2.1 = ((a, t), sd) := ends_serve (Inv := fun u : Held => u.1 = ((a, t), sd))
    (fun x u e => ends_map (ends_any _) fun _ _ => e) _ _ rfl r hr
  simp only [keyed, this, fixed_pure]
  exact pure_le fun e => (if_pos e).ge
theorem to_target (A : Adversary) : (sim (fun _ => unif _) verdict).chance A ≤
    (sim (fun _ => unif _) solved).chance A + (sim (fun _ => unif _) keyed).chance A := by
  refine last_le _ _ (inv_start _) (inv_step) (fun g o u h => ?_) A
  rw [verdict, fixed_wins (read_at g _)]
  refine pure_le fun ⟨k, hk, w⟩ => ?_
  obtain rfl := h.key k hk
  rcases w with ⟨f, hf, ⟨ok, -⟩, new⟩ | ⟨x, -, v⟩
  swap; · exact le_add_left (pure_true (@decide_eq_true _ (_) ⟨x, v⟩)).le
  refine le_add_right (le_of_eq ?_)
  have e : fixed g (recompute u.2.2.read (pkOf u.1.1) f.1 f.2) = .pure (muOf (seenH g u.2.2) (pkOf u.1.1) f.1,
      highOf (seenH g u.2.2) (pkOf u.1.1) f.2, sampleInBall (seenH g u.2.2 f.2.ct)) := by
    simp only [recompute, fixed_bind, fixed_digest (read_at g _), fixed_mu, read_at, PMF.pure_bind, fixed_pure]; rfl
  obtain ⟨m, s⟩ := f
  rw [ok_iff] at ok
  simp only [solved, lastTarget, show u.2.1.key = some _ from hk, show o.forgery = some _ from hf, fixed_bind, fixed_map, e,
    PMF.pure_map, PMF.pure_bind, fixed_left, fixed_check]
  refine pure_true (@decide_eq_true _ (_) ⟨Shared.Gauss.Core.length_muOf .., ok.1.le.trans (by norm_num), ?_⟩)
  have e1 := seen_free g (h.written.fresh (y := w1Encode (highOf (seenH g u.2.2) (pkOf u.1.1) s)) (Shared.Gauss.Core.length_muOf ..) new)
  have e2 := seen_free g (h.written.free (y := s.ct) (by rw [ok.2, length_take48]; decide))
  rw [← e1, ← ok.2, ← e2]
  exact Shared.Games.solves' u.1.1.1.2 u.1.1.2 s.z s.h _
theorem to_lattices (A : Adversary) : (sim real verdict).chance A ≤ toLattices .signing S.D S.R S.C A + 1 / 2 ^ 5000 := by
  have := to_target A; have := keyed_le A; have := Moulin.Proof.Chain.eKey_le
  have e : toLattices .signing S.D S.R S.C A = _ := congrArg₂ (· + ·) (mlwe_eq A) (solved_eq A)
  linarith

/-! ## A new message has a new μ, or two inputs of H give one μ -/
def clash (o : Output) (σ : Pair × State) : Prog Oracle Oracle.Answer Bool := match σ.2.key, o.forgery with
  | some (pk, _), some (m, _) => (fun mu => decide (m ∉ σ.2.log.map Prod.fst ∧ mu ∈ σ.2.log.map Prod.snd)) <$>
      digest (call <| Oracle.hash ·) pk m
  | _, _ => pure false
def begin : Prog Oracle Oracle.Answer (Unit × Pair × State) := (fun s => ((), s, State.empty)) <$> sample Stock.key
def host (x : Call) (σ : Pair × State) : Prog Oracle Oracle.Answer (x.Reply × Pair × State) :=
  (fun y => (y.1, σ.1, y.2)) <$> answer S.D S.R S.C σ.1 x σ.2
theorem message_le (A : Adversary) : (game S.D S.R S.C .message).chance A ≤
    (game S.D S.R S.C .mu).chance A + (Game.on Oracle.law begin (host) clash).chance A := by
  refine last_le _ (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _) (fun g o σ _ => ?_) A
  have e (x) : fixed g (call (Oracle.hash x) : Prog Oracle Oracle.Answer Out) = .pure (g (.hash x)) := rfl
  rw [fixed_wins e, fixed_wins e]
  refine pure_le fun ⟨⟨pk, t⟩, hk, w⟩ => ?_
  rcases w with ⟨⟨m, s⟩, hf, ok, new⟩ | w
  swap; · exact le_add_right (pure_true (@decide_eq_true _ (_) ⟨_, hk, .inr w⟩)).le
  by_cases c : muAt (fun x => g (.hash x)) pk m ∈ σ.2.log.map Prod.snd
  · refine le_add_left (le_of_eq ?_)
    simp only [clash, show σ.2.key = some _ from hk, show o.forgery = some _ from hf, fixed_map, fixed_digest e, fixed_mu, PMF.pure_map]
    exact pure_true (@decide_eq_true _ (_) ⟨new, c⟩)
  · exact le_add_right (pure_true (@decide_eq_true _ (_) ⟨_, hk, .inl ⟨_, hf, ok, c⟩⟩)).le
def Logged (σ : Pair × State) (L : Seen Oracle.Answer) : Prop :=
  ∀ a ∈ σ.2.log, ∃ tr o, tr.length = 64 ∧ ⟨.hash (tr ++ a.1), o⟩ ∈ L ∧ a.2 = take 64 o
theorem answer_log (s) (x : Call) (hx : ∀ no j m r p, x ≠ .commit no j m r p) (σ) : Leaves (·.2.log = σ.log) (answer S.D S.R S.C s x σ) := by
  rcases x with z | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [answer]
  · exact fun _ => rfl
  · exact leaves_ite (fun _ _ => rfl) fun _ => rfl
  · split; exacts [fun _ => rfl, rfl]
  · split; exacts [fun _ _ => rfl, rfl]
  · split; exacts [fun _ _ => rfl, rfl]
  · exact leaves_ite (fun _ _ => rfl) fun _ => rfl
  · split; exacts [leaves_ite (fun _ _ _ => rfl) fun _ => rfl, rfl]
  · exact (hx _ _ _ _ _ rfl).elim
  · split <;> rfl
  · split
    · split_ifs <;> rfl
    · rfl
omit S in
theorem calls_pick {Q : Type} {V : Q → Type} {c : Q → Bool} {H : Bytes → Prog Q V Out} (h : ∀ y, Law.Calls c (H y) 1) (D p mu) :
    Law.Calls c (pick D p H mu) 32 := by
  unfold pick; split_ifs
  · trivial
  · exact calls_add (n := 16 * 1) (m := 16 * 1) (Hop.calls_each fun _ => Shared.Gauss.Core.calls_map _ (h _)) fun _ =>
      calls_add (m := 0) (Hop.calls_each fun _ => Shared.Gauss.Core.calls_map _ (h _)) fun _ => trivial
theorem calls_answer (s) (x : Call) (σ) : Law.Calls (fun _ => true) (answer S.D S.R S.C s x σ) 34 := by
  have one (y) : Law.Calls (fun _ => true) (call (Oracle.hash y) : Prog Oracle Oracle.Answer Out) 1 := calls_one _
  rcases x with z | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [answer]
  · exact ⟨by simp, fun _ => trivial⟩
  · split_ifs; exacts [fun _ _ => trivial, trivial]
  · split; exacts [fun _ _ => trivial, trivial]
  · split; exacts [⟨by simp, fun _ _ _ => trivial⟩, trivial]
  · split; exacts [⟨by simp, fun _ _ _ => trivial⟩, trivial]
  · split_ifs; exacts [fun _ _ => trivial, trivial]
  · split
    · split_ifs; exacts [fun _ _ _ _ => trivial, trivial]
    · trivial
  · split
    · split_ifs
      · refine calls_add (n := 2) (m := 32) (Moulin.Proof.Chain.calls_digest one ..) fun _ => calls_add (m := 0) ?_ fun _ => trivial
        exact calls_pick one ..
      · trivial
    · trivial
  · trivial
  · trivial
attribute [local irreducible] pick digest in
theorem answer_commit (s no j m r p σ) : answer S.D S.R S.C s (.commit no j m r p) σ = pure (none, σ) ∨
    ∃ pk, ∃ f : Bytes → Prog Oracle Oracle.Answer (Option (Vec 6 Fq) × State), (∀ mu, Leaves (·.2.log = (m, mu) :: σ.log) (f mu)) ∧
      answer S.D S.R S.C s (.commit no j m r p) σ = digest (call <| Oracle.hash ·) pk m >>= f := by
  simp only [answer]
  split
  · split_ifs
    · refine .inr ⟨_, _, fun mu => ?_, rfl⟩
      exact leaves_any' _ fun _ => rfl
    · exact .inl rfl
  · exact .inl rfl
theorem clash_le (A : Adversary) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A) (hM : Sends Call.isOracle A M) :
    (Game.on Oracle.law begin (host) clash).chance A ≤ v.collide 1 (64 * (M + 2)) (1 / 2 ^ 512) := by
  refine Hop.collide_le Oracle.law _ _ A watched Call.isOracle clash mark Logged (fun _ => nofun)
    (fun x s L o h => ?_) (fun x σ L _ h => ?_) (fun o σ L h => ?_) v 1 _ _ (by positivity) (fun x s o => ?_) hv
    (fun z z' y a b _ => ?_) ((Hop.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 (fun _ => True) 64 ⟨fun _ _ _ => trivial,
      fun x s _ _ => spends_of (Shared.Gauss.Share.calls_lower _ (Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_answer _ x _)
        (by omega)))) (leaves_true _), fun o σ _ => Shared.Gauss.Share.calls_lower _ ?_⟩)
  · cases x <;> first | exact fun _ => h | cases o
  · rw [host, map_eq_pure_bind, Moulin.Proof.Up.serve_bind]
    refine leaves_bind (P := fun r => Logged (σ.1, r.1.2) r.2) ?_ fun _ h a ha => h a ha
    by_cases hx : ∀ no j m r p, x ≠ .commit no j m r p
    · exact leaves_weaken (leaves_logger watched (answer_log _ x hx _) L) fun r e a ha =>
        let ⟨tr, o, p, q, r⟩ := h a (e.1 ▸ ha); ⟨tr, o, p, e.2 q, r⟩
    push Not at hx
    obtain ⟨no, j, m, r, p, rfl⟩ := hx
    rcases answer_commit σ.1 no j m r p σ.2 with e | ⟨pk, f, hf, e⟩ <;> rw [e]
    · exact h
    intro o o'
    refine leaves_weaken (leaves_logger watched (hf (take 64 o')) _) fun y e a ha => ?_
    rcases List.mem_cons.1 (e.1 ▸ ha) with rfl | ha
    · exact ⟨take 64 o, o', length_take64 o, e.2 List.mem_cons_self, rfl⟩
    · let ⟨tr, o, p, q, r⟩ := h a ha
      exact ⟨tr, o, p, e.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)), r⟩
  · unfold clash
    split
    swap; · exact nofun
    intro y y' e ap
    obtain ⟨new, old⟩ := @of_decide_eq_true _ (_) e
    obtain ⟨a, ha, eq⟩ := List.mem_map.1 old
    obtain ⟨tr, w, len, mem, e'⟩ := h a ha
    have := ap ⟨.hash (tr ++ a.1), w⟩ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)) ⟨.hash (take 64 y ++ _), y'⟩
      List.mem_cons_self (e'.symm.trans eq)
    exact new ((List.append_inj (Oracle.hash.inj this) (len.trans (length_take64 y).symm)).2 ▸ List.mem_map_of_mem ha)
  · cases x <;> first | exact ⟨.ask (.inr _) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ | cases o
  · cases z <;> first | exact Moulin.Proof.Up.take_mass _ | cases a
  · unfold clash
    split
    exacts [Shared.Gauss.Core.calls_map _ (Law.calls_mono (Moulin.Proof.Chain.calls_digest (fun _ => calls_one _) ..) (by omega)), trivial]
end BlockSigner
