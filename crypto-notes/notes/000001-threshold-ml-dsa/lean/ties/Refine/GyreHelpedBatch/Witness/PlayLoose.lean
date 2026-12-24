import Refine.GyreHelpedBatch.Witness.PlayEnd
import Refine.GyreHelpedBatch.Main.Game
/-! # Control: without its ideal MACs the game fails -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Witness (Goes Must Prg Own KeyDone KeyEnd DrawsKey Off relayKey)
open Refine.GyreHelped.Witness (Can)
variable {c : Scene} {key : Keys c} {α β : Type}
open _root_.GyreHelped.Engine.Witness (Desk signCrew)
variable {ω : Table c.p lock} {r : Run c.p} {t : TaskNo c.p} {pk : Rho × Vec 6 Fq} {i : Fin c.N}
/-- The hint without the MACs that were given and that their authors did not make. -/
def bare : Hint c → Hint c
  | .refused x l _ => .refused x l none
  | .helper n e coin _ => .helper n e coin []
  | h => h
/-- The game's host, whose calls test MACs against the public oracles alone. -/
def loose (O : Oracles) (key : Keys c) (ω : Table c.p lock) (a : Ask c) (st : State c) : Run' c (a.Reply × State c) := do
  let g ← sample (unif F11)
  let y ← ((shim O key a st.book).serve (answerAt g ω) st.record).via lift
  rest O key ω a st g ((y.1.1, bare y.1.2.1, y.1.2.2), y.2)
theorem host_eq (O : Oracles) (a : Ask c) (st : State c) : host O key ω a st = (do
    let g ← sample (unif F11)
    let y ← ((shim O key a st.book).serve (answerAt g ω) st.record).via lift
    rest O key ω a st g y) := rfl
theorem bind_congr' {Q R} {γ δ : Type} {P : γ → Prop} {p : Prog Q R γ} {f f' : γ → Prog Q R δ} (h : Leaves P p) (e : ∀ a, P a → f a = f' a) :
    p >>= f = p >>= f' := by
  induction p with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
theorem leaves_served {Q R Q' R'} {γ σ : Type} {P : γ → Prop} {p : Prog Q R γ} (h : Leaves P p) (H : (x : Q) → σ → Prog Q' R' (R x × σ)) (s) :
    Leaves (fun y => P y.1) (p.serve H s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact leaves_bind_all (H x s) fun y => ih y.1 (h y.1) y.2
/-- Requests that test no MAC. -/
def tests : Ask c → Bool | .model _ | .enrol .. | .nonce .. => false | _ => true
theorem loose_eq (O : Oracles) {a : Ask c} (h : tests a = false) (st : State c) : loose O key ω a st = host O key ω a st := by
  have same : Leaves (fun y => bare y.2.1 = y.2.1) (shim O key a st.book) := by
    cases a <;> first | cases h | skip
    case model mv =>
      obtain ⟨mv, f⟩ := mv
      cases mv <;> exact leaves_bind_all _ fun _ => rfl
    case enrol i r =>
      simp only [shim]
      split_ifs <;> first | exact rfl | exact leaves_bind_all _ fun v => by cases v <;> rfl
    case nonce i r =>
      simp only [shim, toParty]
      split
      · rw [if_pos trivial]
        split_ifs
        · refine leaves_bind_all _ fun v => ?_
          cases v with
          | none => exact rfl
          | some m => show bare (Prod.fst (Prod.snd (ite ..))) = Prod.fst (Prod.snd (ite ..)); split_ifs <;> rfl
        · exact rfl
      · exact rfl
  rw [host_eq]
  exact congrArg _ (funext fun g => bind_congr' (leaves_via (leaves_served same _ _) lift) fun y e => by rw [e])
theorem serve_loose (O : Oracles) {q : Prog (Ask c) Ask.Reply α} (h : q.Calls tests 0) (st : State c) :
    q.serve (loose O key ω) st = q.serve (host O key ω) st := by
  induction q generalizing st with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b) st)
  | ask a k ih =>
    show (loose O key ω a st).bind _ = (host O key ω a st).bind _
    rw [loose_eq O (by simpa using h.1)]
    exact congrArg _ (funext fun y => ih y.1 (by simpa using h.2 y.1) y.2)
theorem pass_tests {q : Prg c.p lock α} : (q.via pass).Calls tests 0 := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask mv k ih =>
    refine Prog.Calls.bind_le (a := 0) ?_ ih le_rfl
    unfold pass; split_ifs
    · exact ⟨le_rfl, fun _ => trivial⟩
    · trivial
theorem all_loose {O F} {a : Ask c} {st : State c} {Φ} (h : ∀ g, Does F ω g (shim O key a st.book) st.record fun y s =>
    All F (rest O key ω a st g ((y.1, bare y.2.1, y.2.2), s)) Φ) : All F (loose O key ω a st) Φ := fun g _ =>
  (all_bind (f := fun y : (a.Reply × Hint c × Book c) × Rec c => rest O key ω a st g ((y.1.1, bare y.1.2.1, y.1.2.2), y.2))).2 (all_lift.2 (h g))
/-- A take with MACs that the forger computed, on a label that no helper sent: the book refuses, and the crate's signer takes it. -/
theorem forged_take [Wide] {out} {st : State c} (hT : i.val < c.T) (a : Early key ω r t pk i 0 (sole i r ⟨[ofFn (dig 0)], 1, []⟩) st)
    (l : (st.code.signers i r).isSome) : All calm (loose zero key ω (.take i r (takeBytes c.k (takeOf key r i out 0))) st) (·.2.failed) := by
  obtain ⟨fits, rules, all, signs, len⟩ := ask0_facts (c := c) (r := r)
  have e0 : st.book.signers i r = some ⟨[ofFn (dig 0)], 1, []⟩ := by simp [a.book.1, sole]
  have nn := nonce_named (r := r) hT
  have rd : read (takeBytes c.k) (takeBytes c.k (takeOf key r i out 0)) = some _ := read_enc fun _ e => Hand.takeBytes_inj _ e
  have rs : read (shownBytes (g := (ask0 c).groups.length) (k := c.k)) (shownBytes (lanes0 out)) = some (lanes0 out) :=
    read_enc fun _ e => Hand.shownBytes_injective e
  refine all_loose fun g => Does.mono (Φ := fun y _ => y.1 = .error .Echo ∧ bare y.2.1 = .refused [ofFn (dig r), z64, (ask0 c).bytes, shownBytes (lanes0 out)] 0 none) ?_ ?_
  · simp only [shim, toParty, e0, if_pos (takeOf_small _), if_pos (show Small ([] : List _) by simp [GyreHelped.Small]), Play.take, rd]
    unfold takeOf
    dsimp only
    refine does_else (not_not.2 ⟨rules, signs i hT⟩) ?_
    rw [rs]
    dsimp only
    refine does_else (fun n => n (by rw [nn]; exact List.mem_cons_self)) ?_
    rw [a.book.2.1, List.find?_nil, Option.filter_none]
    exact does_any _ fun _ _ => ⟨rfl, rfl⟩
  rintro ⟨v, h, k'⟩ s' ⟨rfl, e⟩
  obtain ⟨⟨pub, y⟩, hx⟩ := Option.isSome_iff_exists.1 l
  obtain ⟨-, share, pk', -, -, -, -, ok'⟩ := a.fine.1.signers.ok i r _ e0
  obtain ⟨hp, sp, hs, ⟨k1, -, -, -, k5⟩, live, -, held⟩ := ok' _ hx
  let O' := setDigest zero (label "label", [ofFn (dig r), z64, (ask0 c).bytes, shownBytes (lanes0 out)]) 0
  obtain ⟨b, hb, eb, sb⟩ := slice?_small (takeOf_small (key := key) (r := r) (i := i) (out := out) 0)
  obtain ⟨⟨res, y'⟩, run, gives, -⟩ := WP.spec_imp_exists ((((@GyreHelped.signs _ O'.ext O' _ pub (plays_ext O') hp).2 y sp
    (take_congr (take_setDigest (by decide) _ _ _) hs)).2.2.2 b sb).1 (by rw [GyreHelped.Small, held.length_eq]; exact Nat.two_pow_pos _))
  have acc : ∃ u, (accept O' sp.key sp.nonces (bytes b.val)).1 = .ok u := by
    rw [eb, live]
    unfold accept
    rw [show read (takeBytes (c.setting r pk').k) _ = _ from rd]
    unfold takeOf
    dsimp only
    rw [if_neg (not_not.2 ⟨rules, k1 ▸ signs i hT⟩), show read (shownBytes (g := (ask0 c).groups.length) (k := (c.setting r pk').k)) _ = _ from rs]
    dsimp only
    rw [if_neg (fun n => n (by rw [k1]; exact nn ▸ List.mem_cons_self)), if_neg (fun n => n rfl)]
    exact ⟨_, rfl⟩
  obtain ⟨u, acc⟩ := acc
  have : (sp.take O' (bytes b.val)).1 = .ok u.length := by
    unfold Signer.take
    rcases e' : accept O' sp.key sp.nonces (bytes b.val) with ⟨_, _⟩
    rw [e'] at acc; cases acc; rfl
  rw [this] at gives
  obtain ⟨n, rfl⟩ : ∃ n, res = .Ok n := by cases res with | Ok n => exact ⟨n, rfl⟩ | Err _ => exact gives.elim
  show All calm (rest zero key ω _ st g ((_, bare h, k'), s')) _
  rw [e]
  refine (all_pure (F := calm)).2 ?_
  rw [some?_ok (y := (some (.ok (le 8 n.val)), { st.code with
    signers := update st.code.signers i (update (st.code.signers i) r (some (pub, y'))) })) (by simp only [act, hx, hb, need, bind_tc_ok]; erw [run]; simp [sent])]
  exact .inr (by simp [Ask.answers, Except.isOk, Except.toBool])

/-- **Control.** If the calls test MACs against the public oracles alone, some forger sets the flag of failure with positive chance, while it
never wins the game itself at a count of zero runs, where only that flag could win. In the proof it starts no batch and no hand-off, and a
signer answers a take that the reduction refuses. -/
theorem unspoiled_fails [Wide] (c : Scene) (key : Keys c) (r : Run c.p) (g : 1 ≤ c.groups) (n : ℕ) : ∃ B : Forger c,
    0 < W.Pr (do let ω ← sample (tables c.p lock); let y ← aside Raw.law (B.serve (loose zero key ω) first); pure y.2.failed) ∧
    W.Pr (game zero key 0 n B) = 0 := by
  obtain ⟨k, _, _, hk⟩ := drawn
  let t : TaskNo c.p := ⟨1, by show 1 < c.groups + 1; omega⟩
  obtain ⟨ω, -, hd, -⟩ := Engine.Witness.exists_table (own c) c.ok 0 (ridOf r t) rfl GyreHelped.expand k (0, 0, 0, 0)
  obtain ⟨i, hT, hi⟩ := honest_signer c
  let out : Circuit.Out c.k (Fin c.k → Fq) := ⟨0, 0, 0, fun _ => ⟨[], 0⟩, 0, fun _ => false⟩
  let q := (relayKey GyreHelped.expand slots (own c) r).via pass >>= fun _ => request (.enrol i r) >>= fun _ => request (.nonce i r)
  refine ⟨q >>= fun _ => request (.take i r (takeBytes c.k (takeOf key r i out 0))) >>= fun _ => pure (r, [], []),
    ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _), le_antisymm ((carries inferInstance c zero key _ 0 n).1.trans (le_of_eq ?_)) ENNReal.toReal_nonneg⟩
  · have early : Plays zero key calm ω q first fun _ st => Early key ω r t _ i 0 (sole i r ⟨[ofFn (dig 0)], 1, []⟩) st ∧ (st.code.signers i r).isSome :=
      (key_played calm_ok calm_off (own c) r hd).bind fun K st h => (enrols (steps c _ _) (hk c r).1 hi st
        ⟨(early hi h.1 h.2).1, by rw [(early (t := t) hi h.1 h.2).2]; exact Nat.zero_le _⟩).bind fun _ st' h' =>
          (nonces (steps c _ _) hi st' h'.2).mono fun _ _ h => h.2
    have calls : q.Calls tests 0 := Prog.Calls.bind_le (a := 0) pass_tests (fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) le_rfl
    have all : All calm ((q >>= fun _ => request (.take i r (takeBytes c.k (takeOf key r i out 0))) >>= fun _ =>
        pure (r, ([] : Bytes), ([] : Bytes))).serve (loose zero key ω) first) (·.2.failed) := by
      rw [serve_bind', serve_loose _ calls, all_bind]
      exact All.mono early fun y h => all_bind.2 ((forged_take hT h.1 h.2).mono fun _ f => f)
    obtain ⟨y, f, can⟩ := all.aside
    exact (PMF.mem_support_iff _ _).1 (Can.bind (.sample (tables_support ω)) (Can.bind can (.pure (eq_true f).symm)))
  · have inv {γ δ : Type} {p : Pg γ} {f : γ → Pg δ} {b} (h : GyreHelped.Witness.Can b (p >>= f)) :
        ∃ a, GyreHelped.Witness.Can b (f a) := by
      rw [GyreHelped.Witness.Can, law_seq, PMF.mem_support_bind_iff] at h; exact let ⟨a, _, h⟩ := h; ⟨a, h⟩
    refine (ENNReal.toReal_eq_zero_iff _).2 (.inl ((PMF.apply_eq_zero_iff _ _).2 fun h => ?_))
    obtain ⟨⟨⟨r', m, σ⟩, s, ω'⟩, h⟩ := inv h
    obtain ⟨x, h⟩ := inv h
    have one {P : Prop} (h : GyreHelped.Witness.Can True (pure P)) : P := by
      rw [GyreHelped.Witness.Can, Env.law_pure, PMF.support_pure] at h; exact of_eq_true (Set.mem_singleton_iff.1 h).symm
    obtain ⟨-, h1, -, h2, -⟩ := one h
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h2)] at h1; cases h1
end Refine.GyreHelpedBatch.Play.Witness
