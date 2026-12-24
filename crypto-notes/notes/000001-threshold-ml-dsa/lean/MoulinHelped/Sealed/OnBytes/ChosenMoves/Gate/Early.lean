import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.StoresTop
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Vetted.Proof
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Gate.ControlStatement
/-! # The control holds -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinHelped.ByteMove.Hand (Tri Sit tK tH Kind zeros commonOf privateOf listOf handOf sumOf Plain keyTask handTask)
open MoulinHelped.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.ByteMove.Hand (Sc lvl lvl_out)
abbrev ruleV : Model (onBytes kem Tri) := vetting kem Tri
theorem same_of (o l) (c : Board) (h : ∀ x ∈ l, joining (G := Tri) (.inr x.2) = none) : (eval o ((sending kem l).serve ruleV.answer c)).2 = after o l c := by
  induction l generalizing c with
  | nil => rfl
  | cons y l ih =>
    refine (congrArg Prod.snd (eval_bind o (ruleV.answer (.step y.1 0 (.inr y.2)) c) fun r => (sending kem l).serve ruleV.answer r.2)).trans ?_
    rw [after_cons, Vetted.passes_on c _ _ _ fun z v => by rw [h y (.head _)] at v; cases v]
    exact ih _ fun x m => h x (.tail _ m)
theorem memV (o : Answers) (p : Prog (Threshold.Move (onBytes kem Tri)) Threshold.Move.Reply Unit) :
    eval o (p.serve ruleV.answer start) ∈ (fixed o (ruleV.play Tri.corrupt fun _ => p)).support := by
  rw [Model.play, Hop.fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨(([], ()), start.state, start.shared), ?_, by rw [show Tri.corrupt = ∅ from rfl, toList_empty]; exact eval_mem _ _⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem base : ∃ (key : KeyInfo) (o : _) (l : _), ∃ y ∈ (fixed o ((vetting kem Tri).play Tri.corrupt fun _ => sending kem l)).support,
    y ∈ (fixed o ((Model.static fun c => c.T - 1 : Model (onBytes kem Tri)).play Tri.corrupt fun _ => sending kem l)).support ∧
    ¬ RealKem.Twice kem (wire kem Tri) (asRead y.2) ∧ ¬ Split y.2 ∧ let c := RealKem.plain (asRead y.2); Stored c.log key ∧ ¬ Gated c.log ∧ Budget c.log ∧ Capped c.log := by
  obtain ⟨S, S', ok, ok', t₁, t₂, home, g₂, T₂, k₂, s₁, s₂⟩ := plots formPart
  obtain ⟨f, tb⟩ := tablePart S.g S.T (t₁ ▸ ok.ok.plain)
  obtain ⟨a, q, mem, st⟩ := tb 0
  let j : Sit := ⟨0, by decide⟩; let j' : Sit := ⟨1, by decide⟩
  have a₁ : seats S.t = Tri.members 0 := t₁ ▸ MoulinHelped.ByteMove.Hand.Script.Kind.act rfl
  have hj : j ∈ seats S.t := a₁ ▸ (by decide : j ∈ Tri.members 0)
  have form := formPart _ ok.kind
  have run : ∀ n ≤ 32, ∃ l : List (Sit × Bid), (∀ x ∈ l, joining (G := Tri) (.inr x.2) = none) ∧ let c := after (tableAt S.g f 0) l start
      Clear c ∧ Desked S 0 0 [] n j (c.state j).1.1.2 ∧ (∀ e ∈ (seen c).events, ∃ y : Said Tri, e = .step j 0 (.inr (.copy 0 0)) y [] ∧ y.trusts = none ∧ ∀ z ∈ y.mark, z.1 = tK ∧ z.2.1 = 0) ∧
      (passAt S.t + S.sto < n → Stored (seen c) S.key) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨[], nofun, ⟨fun _ h => (nomatch h), fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ => rfl⟩,
        ⟨rfl, fun _ _ => rfl, nofun, ⟨fun _ => none, ∅⟩, rfl⟩, fun _ h => (nomatch h), fun h => by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨l, hl, h⟩ := ih (by omega)
      refine ⟨l ++ [(j, if n = 0 then .open 0 (encode (partsOf tK)) 0 0 none (roster 0) (roster 1) else .feed 0 (.reply (replyTo S.t (S.B (n - 1)) (n - 1) j)))], fun x m => (List.mem_append.1 m).elim (hl x) fun m => by rw [List.mem_singleton.1 m]; dsimp only; split_ifs <;> rfl, ?_⟩
      dsimp only at h ⊢
      rw [after_append, after_cons]
      generalize after (tableAt S.g f 0) l start = c at h ⊢
      obtain ⟨cl₀, dk, ev, sto⟩ := h
      show Clear (eval _ (rule.answer (.step j 0 (.inr _)) c)).2 ∧ Desked S 0 0 [] _ j ((eval _ (rule.answer (.step j 0 (.inr _)) c)).2.state j).1.1.2 ∧
        (∀ e ∈ (seen (eval _ (rule.answer (.step j 0 (.inr _)) c)).2).events, _) ∧ (_ → Stored (seen (eval _ (rule.answer (.step j 0 (.inr _)) c)).2) S.key)
      rcases n with _ | n
      · obtain ⟨κ₀, nm⟩ := dk.named
        have g₁ : Gives j (c.state j).1.1.2 (.open 0 (encode (partsOf tK)) 0 0 none (roster 0) (roster 1)) (.start 0 S.t (2 ^ 64, 0) (partsOf S.t) (aboutOf S.t)) := by rw [t₁]; exact .make (a₁ ▸ hj)
        obtain ⟨x, w, e, cl⟩ := st c j _ _ cl₀ g₁
        obtain ⟨d₁, d₂, -, d₄⟩ := dk.opens ok form (q j) hj (κ := ⟨fun _ => none, ∅⟩) (by rw [t₁, Desk.holds, (formPart tK (.inl rfl)).shape]; exact if_pos rfl) (by rw [t₁]; rfl) (2 ^ 64, 0)
        rw [if_pos rfl, e]
        refine ⟨cl, by dsimp only; rw [update_self]; exact d₁, fun e m => (List.mem_cons.1 m).elim (fun u => ⟨_, u, ?_, fun z w => by rw [d₂] at w; cases w⟩) (ev e), fun u => by have := ok.ok.long; omega⟩
        exact Option.eq_none_iff_forall_ne_some.2 fun z u => by have := (d₄ z u).2; rw [t₁] at this; cases this
      · obtain ⟨x, w, e, cl⟩ := st c j _ _ cl₀ (.feed 0 (replyTo S.t (S.B n) n j))
        obtain ⟨d₁, d₂, d₃, d₄⟩ := dk.feeds ok form (q j) hj (fun i h out => by rw [t₁]; exact (q j).make (a₁ ▸ hj) ..) (by rw [t₁]; show _ < 31; omega)
        rw [if_neg n.succ_ne_zero, Nat.add_sub_cancel, e]
        refine ⟨cl, by dsimp only; rw [update_self]; exact d₁, fun e m => (List.mem_cons.1 m).elim (fun u => ⟨_, u, d₃, fun z w => ?_⟩) (ev e), fun u => ?_⟩
        · rw [d₂] at w; cases w; rw [t₁]; exact ⟨rfl, rfl⟩
        · by_cases b : n + 1 = passAt S.t + S.sto
          · exact ⟨j, 0, _, _, [], .head _, (d₄ b).1⟩
          · obtain ⟨i, r, x, y, nt, m, k⟩ := sto (by omega); exact ⟨i, r, x, y, nt, .tail _ m, k⟩
  obtain ⟨l, hl, h⟩ := run 32 le_rfl
  have eV : (eval (tableAt S.g f 0) ((sending kem l).serve ruleV.answer start)).2 = after (tableAt S.g f 0) l start := same_of _ _ _ hl
  refine ⟨S.key, tableAt S.g f 0, l, _, memV _ _,
    by rw [show eval (tableAt S.g f 0) (Prog.serve ruleV.answer _ start) = _ from Prod.ext (Subsingleton.elim ..) eV]; exact mem _, ?_⟩
  rw [eV]
  clear eV
  dsimp only at h
  generalize after (tableAt S.g f 0) l start = c at h ⊢
  obtain ⟨cl, -, ev, sto⟩ := h
  refine ⟨fun ⟨i, _, x, u, y, v, _, w⟩ => w ((cl.made i x u).trans (cl.made i y v).symm), fun ⟨i, _, x, u, y, v, q, w⟩ => w ((cl.tops i x u).trans (q ▸ (cl.tops i y v).symm)), ?_⟩
  have ran {t rid} (v : Ran (seen c) t rid) : t = tK ∧ rid = 0 := by
    obtain ⟨_, _, _, _, _, _, m, e⟩ := v
    obtain ⟨y, u, -, k⟩ := ev _ m
    cases u; exact k _ e
  have one' (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  refine ⟨sto (by rw [t₁, s₁]; decide), fun gt => ?_, fun t rid v => ⟨j', ?_, fun u => ?_, ?_⟩, ⟨one' _ 0 fun y ⟨_, v⟩ => (ran v).2, one' _ 0 fun y ⟨_, _, _, v⟩ => (ran v).2⟩,
    fun _ _ _ _ _ _ m => (by obtain ⟨_, u, -⟩ := ev _ m; cases u), fun b i r x y nt b' e z m => (by
      obtain ⟨_, u, w, -⟩ := ev (.step i r x y nt) (by rw [show (seen c).events = _ from e]; exact List.mem_append_right _ (.head _))
      cases u; rw [w] at m; cases m)⟩
  · obtain ⟨i, r, x, y, nt, m, k⟩ := sto (by rw [t₁, s₁]; decide)
    obtain ⟨b, b', e⟩ := List.append_of_mem m
    obtain ⟨t, rid, n, mk, -, -, -, -, -, -, -, all⟩ := gt b i r x y nt b' e _ k
    obtain ⟨rfl, -⟩ := ran ⟨_, _, _, _, _, _, m, mk⟩
    obtain ⟨_, _, _, _, m', -⟩ := all j' (by decide) 0 (by omega)
    obtain ⟨_, u, -⟩ := ev _ (by rw [show (seen c).events = _ from e]; exact List.mem_append_right _ (.tail _ m'))
    exact absurd (Event.step.inj u).1 (by decide)
  · obtain ⟨rfl, -⟩ := ran v; exact mem_union_left _ (show j' ∈ Tri.members 0 by decide)
  · obtain ⟨_, u, -⟩ := ev _ u; cases u
  · have : ages (seen c) j' rid = [] := List.filterMap_eq_nil_iff.2 fun e m => by
      obtain ⟨⟨_, _, _ | ⟨t, r, n⟩, _, _, _⟩, rfl, -⟩ := ev e m
      exacts [rfl, if_neg fun h => absurd h.1 (by decide)]
    exact this ▸ List.nodup_nil
theorem early : Making.Early := by
  obtain ⟨key, o, l, y, m', m, a, b, -, c⟩ := base
  exact ⟨Tri, site, kem, o, l, MoulinHelped.Witness.trio_ok 2, fun _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]),
    MoulinHelped.ByteMove.Wit.plain_fail, even_codes.1, even_codes.2, y, m', m, a, b, congrArg pure (eq_true c), congrArg pure (eq_true ⟨c.1, c.2.1, c.2.2.1⟩)⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen
