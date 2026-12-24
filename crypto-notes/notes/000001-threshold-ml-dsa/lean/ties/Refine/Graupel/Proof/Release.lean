import Refine.Graupel.Proof.Game
import Refine.Graupel.Proof.Gate
import Refine.Graupel.Proof.HashSeparates
import Refine.Graupel.Statement.Release
import Refine.GraupelFhe.Proof.Engine
import Graupel.Release.Main
/-! # The count at a true release carries to the code -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust graupel _root_.Graupel Refine.GraupelFhe Finset Function
  MeasureTheory
open scoped ENNReal
theorem Coupled.right_support {α β : Type} {Rel : α → β → Prop} {p : PMF α} {q : PMF β} (c : Coupled Rel 1 0 p q) :
    Coupled (fun a b => Rel a b ∧ b ∈ q.support) 1 0 p q := fun F F' h1 h => by
  refine (c F (fun b => if b ∈ q.support then F' b else ⊤) h1 fun a b r => ?_).trans (le_of_eq ?_)
  · split_ifs with m; exacts [h a b ⟨r, m⟩, le_top]
  · exact congrArg (1 * · + 0) (le_antisymm (mean_mono _ fun b m => (if_pos m).le) (mean_mono _ fun b m => (if_pos m).ge))
theorem both {α β : Type} {R : α → β → Prop} {l l'} (h : List.Forall₂ R l l') : (∀ a ∈ l, ∃ b ∈ l', R a b) ∧ ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => exact ⟨nofun, nofun⟩
  | cons r _ ih => exact ⟨List.forall_mem_cons.2 ⟨⟨_, .head _, r⟩, fun a m => let ⟨b, n, o⟩ := ih.1 a m; ⟨b, .tail _ n, o⟩⟩,
      List.forall_mem_cons.2 ⟨⟨_, .head _, r⟩, fun a m => let ⟨b, n, o⟩ := ih.2 a m; ⟨b, .tail _ n, o⟩⟩⟩
theorem readsAtRelease : ReadsAtRelease := fun C p st t rid view live b told y z => by
  rcases b with _ | (_ | ⟨t', view', bodies, kept⟩ | _) <;> simp only [Setting.Told] at told
  obtain ⟨-, string, batch, -, hv, lives, own, -⟩ := told
  have find (a k) (e : live a = some k) : ∃ l ∈ st.live.val, C.HoldsLive l a k :=
    (both lives).2 (a, k) (List.mem_filterMap.2 ⟨a, List.mem_finRange a, by rw [e]; rfl⟩)
  have back (l) (m : l ∈ st.live.val) (a : Attempt) (e : l.number.val = a.val) : ∃ k ∈ live a, C.HoldsLive l a k := by
    obtain ⟨⟨a', k'⟩, m', o⟩ := (both lives).1 l m
    obtain ⟨a'', -, q⟩ := List.mem_filterMap.1 m'
    obtain ⟨k'', q, q'⟩ := Option.map_eq_some_iff.1 q
    cases q'
    obtain rfl : a' = a := Fin.ext (o.1.symm.trans e)
    exact ⟨_, q, o⟩
  have fit (a) : (live a).isSome ↔ ∃ l ∈ st.live.val, l.number.val = a.val :=
    ⟨fun s => let ⟨k, e⟩ := Option.isSome_iff_exists.1 s; (find a k e).imp fun l o => ⟨o.1, o.2.1⟩,
      fun ⟨l, m, e⟩ => let ⟨k, q, _⟩ := back l m a e; Option.isSome_iff_exists.2 ⟨k, q⟩⟩
  have alike := C.law.alike
  rw [← hv]
  refine ⟨fun ⟨S, v, set, e, shape, at', v', vv, l, ml, num, o, mo, ⟨ct, hct, value⟩, bit⟩ => ?_, fun ⟨v, shape, e, at', k, lv, v', vv, opens⟩ => ?_⟩
  · obtain rfl : S = t.signers := numbers_inj (set.symm.trans batch.1.1.2.1)
    obtain ⟨k, lv, hl⟩ := back l ml _ num
    obtain ⟨o', mo', -, -, part, -⟩ := (own _ k lv).2.2
    cases mo.symm.trans mo'
    let refused := Aeneas.Std.Array.make 32#usize (List.ofFn fun cell : Fin 32 => !window (128 * cell) (rangeOf v')) (by simp)
    have cells : refused.val = List.ofFn fun cell : Fin 32 => !window (128 * cell) (rangeOf v') := by simp only [refused]; rfl
    obtain ⟨r, hr, ct', h₁, h₂⟩ := (spec_equiv_exists _ _).1 (bit refused cells)
    have h₃ := C.law.reject_bit _ _ _ refused _ part cells
    rw [hr, spec_ok] at h₃
    refine ⟨v, fun a => (shape a).trans (fit a).symm, e, at', k, lv, v', vv, ?_, ?_⟩
    · rw [alike.value, ← hct.unique hl.2.2.2.2.1]; exact value
    · rw [alike.reject, ← h₁.unique h₃]; exact h₂
  · obtain ⟨l, ml, hl⟩ := find _ k lv
    obtain ⟨o, mo, -, -, part, -⟩ := (own _ k lv).2.2
    refine ⟨t.signers, v, batch.1.1.2.1, e, fun a => (shape a).trans (fit a), at', v', vv, l, ml, hl.1, o, mo, ⟨_, hl.2.2.2.2.1, ?_⟩,
      fun refused e => spec_mono (C.law.reject_bit _ _ _ refused _ part e) fun bit hb => ⟨_, hb, ?_⟩⟩
    · have := opens.1; rwa [alike.value] at this
    · have := opens.2; rwa [alike.reject] at this
namespace Deployment
variable (D : Deployment) (O : Table')
abbrev Noted := Record × Config (scheme D.F D.T D.N) × List Release.Entry
def notedC (x : D.Moves) (g : Config (D.schemeWith (D.codeStep O)) × List D.Last) : PMF (x.Reply × Config (D.schemeWith (D.codeStep O)) × List D.Last) :=
  Common.fixed O ((D.pass (D.codeStep O) x).serve (fun x g => (fun r => (r.1, r.2, D.lasts _ g.1 x r.1 ++ g.2)) <$> (D.modelWith _).answer x g.1) g)
def notedM (x : D.Moves) (u : D.Noted) : PMF (x.Reply × D.Noted) :=
  Common.fixed O ((fun r => (r.1.1, r.1.2, r.2)) <$> (D.host x u.1).serve (Release.answer D.F D.T D.N) u.2)
/-- What a move of the adversary adds to the record of the crate's game. -/
def added (g : Config (D.schemeWith (D.codeStep O))) : (x : D.Moves) → x.Reply → List D.Last
  | .step i r x, y => D.lasts _ g (.step i r x) y
  | _, _ => []
theorem notedC_eq (x g l) : D.notedC O x (g, l) = (D.hostC O x g).map fun r => (r.1, r.2, D.added O g x r.1 ++ l) := by
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, y⟩
  · rw [hostC_oracle, PMF.pure_map]; rfl
  iterate 2 simp only [notedC, hostC, pass, serve_call, fixed_map']; rfl
  exact y.elim
theorem notedM_fst (x) (u : D.Noted) : (D.notedM O x u).map (fun r => (r.1, r.2.1, r.2.2.1)) = D.hostM O x (u.1, u.2.1) := by
  have e := _root_.Graupel.Out.serve_onto (H := Release.answer D.F D.T D.N) (h := (model D.F D.T D.N).answer) Prod.fst
    (fun x s => (Functor.map_map ..).trans (id_map _)) (D.host x u.1) u.2
  rw [hostM, ← e, notedM, ← fixed_map', Functor.map_map, Functor.map_map]
def Kept (p : Party → State D.E) (lC : List D.Last) (u : D.Noted) : Prop :=
  (∀ j, (u.2.1.state j : State D.E).secrets = (p j).secrets) ∧
    ∀ c run z, (c, run, z) ∈ u.2.2 → ∃ x b, (c, run, x, b) ∈ lC ∧ Opens D.I (D.load (p c).secrets.table).engine D.F p x b (z.1.view, z.1.attempt)
theorem step_secrets (s : State D.E) (r x seed) : (D.modelStep O s r x seed).2.secrets = s.secrets := by
  have all {α : Type} {p : Code D.E α} {P} (h : Leaves P p) (g) : P (value g seed p) := by
    induction p with
    | ret a => exact h
    | draw q k ih => exact ih _ (h _)
    | ask x k ih => exact ih _ (h _)
  unfold modelStep
  split
  · rfl
  refine all (P := fun y : Output × State D.E => y.2.secrets = s.secrets) ?_ _
  unfold _root_.Graupel.step
  dsimp only
  repeat' first
    | exact rfl
    | with_reducible refine Hop.leaves_map _ fun _ => ?_
    | with_reducible refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
    | split
/-- What a move does to the model's secrets and record. -/
def Moved (x : D.Moves) (u : D.Noted) (r : x.Reply × D.Noted) : Prop :=
  (∀ j, (r.2.2.1.state j : State D.E).secrets = (u.2.1.state j : State D.E).secrets) ∧ (r.2.2.2 = u.2.2 ∨ ∃ i run y v z seed m n,
    (⟨x, r.1⟩ : (x : D.Moves) × x.Reply) = ⟨.step i run (.inr (some y)), some (some m, n)⟩ ∧ ¬ u.1.corrupt i ∧
    decode (u.1.run i run) y = .values v ∧ (D.modelStep O (u.2.1.state i) run (.inr (.values v)) seed).1.1 = .responseShares z ∧
    r.2.2.2 = Release.entries D.F D.T D.N u.2.1 (.step i run (.inr (.values v))) (some (.responseShares z, [])) ++ u.2.2)
theorem moved (x : D.Moves) (u : D.Noted) : ∀ r ∈ (D.notedM O x u).support, D.Moved O x u r := by
  have stay (y : x.Reply) (w) (e : D.host x u.1 = pure (y, w)) : ∀ r ∈ (D.notedM O x u).support, D.Moved O x u r := fun r m => by
    rw [notedM, e] at m
    cases (PMF.mem_support_pure_iff ..).1 m
    exact ⟨fun _ => rfl, .inl rfl⟩
  rcases x with z | ⟨i, run, x⟩ | i | ⟨_, y⟩
  · intro r m; cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨fun _ => rfl, .inl rfl⟩
  rotate_left
  · exact stay _ _ rfl
  · exact y.elim
  have forward (x' w') (e : D.host (.step i run x) u.1 = (fun y => (y.map fun y => (reply (u.1.run i run).signers y.1, y.2),
      y.elim u.1 fun y => Record.next w' i run x' y.1)) <$> call (Q := Move (scheme D.F D.T D.N)) (R := Move.Reply) (.step i run x'))
      (values : ∀ v, x' = .inr (.values v) → ∃ y, x = .inr (some y) ∧ ¬ u.1.corrupt i ∧ decode (u.1.run i run) y = .values v) :
      ∀ r ∈ (D.notedM O (.step i run x) u).support, D.Moved O (.step i run x) u r := fun r m => by
    rw [notedM, e, serve_map, serve_call, Release.answer, fixed_map', fixed_map', fixed_map', PMF.map_comp, PMF.map_comp] at m
    obtain ⟨a, ma, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    by_cases ok : ¬ u.2.1.log.Corrupt i ∧ (model D.F D.T D.N).allows u.2.1.log i run x' ∧ (x'.isLeft → ∀ t, ¬ u.2.1.log.Started i run t)
    swap
    · rw [D.answerM_neg O _ _ _ _ ok] at ma
      cases (PMF.mem_support_pure_iff ..).1 ma
      refine ⟨fun _ => rfl, .inl ?_⟩
      rcases x' with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl
    rw [D.answerM_pos O _ _ _ _ ok] at ma
    obtain ⟨seed, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ma
    refine ⟨fun j => ?_, ?_⟩
    · by_cases q : j = i
      · subst q
        exact (congrArg State.secrets (update_self j (D.modelStep O (u.2.1.state j) run x' seed).2 u.2.1.state)).trans (D.step_secrets O ..)
      · exact congrArg State.secrets (update_of_ne q ..)
    by_cases c : ∃ v z, x' = .inr (.values v) ∧ (D.modelStep O (u.2.1.state i) run x' seed).1.1 = .responseShares z
    · obtain ⟨v, z, rfl, out⟩ := c
      obtain ⟨y, rfl, hon, dec⟩ := values v rfl
      refine .inr ⟨i, run, y, v, z, seed, _, _, congrArg (fun o => (⟨.step i run (.inr (some y)), some (reply (u.1.run i run).signers o, _)⟩ :
        (x : D.Moves) × x.Reply)) out, hon, dec, out, ?_⟩
      exact (congrArg (fun o => Release.entries D.F D.T D.N u.2.1 (.step i run (.inr (.values v)))
        (some (o, (D.modelStep O (u.2.1.state i) run (.inr (.values v)) seed).1.2)) ++ u.2.2) out).trans rfl
    · refine .inl ((congrArg (· ++ u.2.2) ?_).trans (List.nil_append _))
      show Release.entries D.F D.T D.N u.2.1 (.step i run x') (some ((D.modelStep O (u.2.1.state i) run x' seed).1.1, _)) = []
      generalize (D.modelStep O (u.2.1.state i) run x' seed).1.1 = o at c
      rcases x' with _ | (_ | _ | _ | _ | _ | _ | v) <;> try rfl
      cases o <;> first | rfl | exact (c ⟨_, _, rfl, rfl⟩).elim
  rcases x with c | x
  · by_cases cap : Capped (c :: u.1.commands)
    exacts [forward _ _ (if_pos cap) nofun, stay _ _ (if_neg cap)]
  by_cases bad : u.1.corrupt i
  · exact stay _ _ (if_pos bad)
  rcases e : u.1.run i run with _ | _ | _ | _ | _ | _ <;> rcases x with _ | y <;>
    first
    | exact stay _ _ (by simp only [host, if_neg bad, e]; rfl)
    | (by_cases fit : y.length + 321 ≤ Usize.max
       · exact forward (.inr (decode _ y)) u.1 (by simp only [host, if_neg bad, e, if_pos fit]; rfl) fun v h => ⟨y, rfl, bad, e ▸ Sum.inr.inj h⟩
       · exact stay _ _ (by simp only [host, if_neg bad, e, if_neg fit]; rfl))
theorem plaintext_eq {s s' : Party → State D.E} (h : ∀ j, (s j).secrets = (s' j).secrets) : Release.plaintext s = Release.plaintext s' := by
  funext S m ct; simp only [Release.plaintext, h]
theorem noted_coupled (hP : Parties) {p : Party → State D.E} (x : D.Moves) (gC lC) (u : D.Noted) (h : D.Link O gC u.1 u.2.1)
    (k : D.Kept p lC u) :
    Coupled (fun r r' => r.1 = r'.1 ∧ D.Link O r.2.1 r'.2.1 r'.2.2.1 ∧ D.Kept p r.2.2 r'.2) 1 0 (D.notedC O x (gC, lC)) (D.notedM O x u) := by
  have cp := D.move_coupled O hP x gC u.1 u.2.1 h
  rw [← notedM_fst, ← PMF.map_id (D.hostC O x gC)] at cp
  rw [notedC_eq, ← PMF.map_id (D.notedM O x u)]
  refine Coupled.map ((Coupled.right_support cp.of_map).mono (fun a b ⟨⟨e, link⟩, m⟩ => ⟨e, link, ?_⟩) le_rfl le_rfl)
  obtain ⟨same, rest⟩ := D.moved O x u b m
  refine ⟨fun j => (same j).trans (k.1 j), fun c run z mem => ?_⟩
  have old (mem : (c, run, z) ∈ u.2.2) : ∃ x' y, (c, run, x', y) ∈ D.added O gC x a.1 ++ lC ∧ Opens D.I (D.load (p c).secrets.table).engine D.F p x' y (z.1.view, z.1.attempt) :=
    let ⟨x', y, n, o⟩ := k.2 c run z mem; ⟨x', y, List.mem_append_right _ n, o⟩
  obtain e' | ⟨i, r, y, v, zs, seed, m', n, e', hon, dec, out, e''⟩ := rest
  · exact old (e' ▸ mem)
  change (c, run, z) ∈ b.2.2.2 at mem
  rw [e''] at mem
  refine (List.mem_append.1 mem).elim (fun mem => ?_) old
  have e : a.1 = b.1 := e
  obtain ⟨rfl, e'⟩ := Sigma.mk.inj e'
  replace e' := e.trans (eq_of_heq e')
  have hp := h.parties i hon
  obtain ⟨rfl, t, rid, I, ph⟩ := D.decode_values O hp dec out
  have hi := GameStepW2.hi_of O hp r (by simp [ph])
  have held := hp.runs r hi
  rw [ph] at held
  obtain ⟨st, hm⟩ : ∃ st, (gC.state i).run r = .told st := by cases e : (gC.state i).run r <;> simp_all [HeldRel]
  rw [hm] at held
  obtain ⟨view, live, was, -, -, told⟩ := held
  have fit := D.on_of_responseShares O was out
  simp only [Release.entries, was] at mem
  obtain ⟨at', -, mem⟩ := List.mem_filterMap.1 mem
  obtain ⟨kp, lv, mem⟩ := Option.bind_eq_some_iff.1 mem
  obtain ⟨v', vv, mem⟩ := Option.bind_eq_some_iff.1 mem
  split_ifs at mem with opens
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj mem) |>.imp_right Prod.mk.inj
  rw [was] at told
  refine ⟨st, valuesBytes v, List.mem_append_left _ (by rw [e']; simp only [added, lasts, hm]; exact List.mem_singleton_self _), ?_⟩
  rw [← k.1 i]
  refine (readsAtRelease (D.setting O _ hp.dealt hi) p st t rid view live _ told _ (_, at')).2 ⟨v, fit, rfl, rfl, kp, lv, v', vv, ?_⟩
  unfold Release.Opens at opens ⊢
  rwa [D.plaintext_eq k.1] at opens
theorem released_from (hP : Parties) (C : Finset Party) (A : D.Attacker) {d : Table × (Party → State D.E)}
    (hd : ∀ i, D.Dealt O (d.2 i).secrets ∧ (d.2 i).secrets.id = i ∧ (d.2 i).run = (fun _ => .idle) ∧ (d.2 i).batch = (fun _ => none) ∧
      (d.2 i).secrets.table = d.1 ∧ (d.2 i).secrets.handle = D.F.hash (.sharing (d.2 i).secrets.table.toPublished D.T D.N)) :
    let f := D.step (D.X O)
    (mean (Common.fixed O (D.recorded f C A d)) fun r => mean (Common.fixed O ((D.modelWith f).forged 4
      (fun w x => ∀ y z, (D.modelWith f).New w (D.Released f d.2 r.2.2 w y z) true 4 x) r.1 r.2.1)) ind) ≤
    mean (Common.fixed O ((D.relay A (d.1, fun i => if i ∈ C then some (d.2 i) else none)).serve (Release.answer D.F D.T D.N)
      (⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩, []))) fun r => mean (Common.fixed O (Release.goal D.F D.T D.N r.2.2 r.1 r.2.1)) ind := by
  unfold recorded
  simp only []
  let start : D.Noted := (⟨fun i => (if i ∈ C then some (d.2 i) else none).isSome, [], fun _ _ => .idle, fun _ _ => none, D.file d.1⟩,
    ⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩, [])
  let v : Table × (Party → Option D.Machine) := (d.1, fun i => if i ∈ C then some (D.machine (d.2 i).secrets) else none)
  have eM : Common.fixed O ((D.relay A (d.1, fun i => if i ∈ C then some (d.2 i) else none)).serve (Release.answer D.F D.T D.N) start.2) =
      (lawWith (D.notedM O) (A v) start).map fun r => (r.1, r.2.2) := by
    simp only [relay, serve_map, serve_serve_pair]
    rw [fixed_map', fixed_map', fixed_serve, PMF.map_comp]
    congr 2
    refine congrArg A (Prod.ext rfl (funext fun i => ?_))
    show Option.map _ (if i ∈ C then _ else _) = if i ∈ C then _ else _
    by_cases hi : i ∈ C
    · rw [if_pos hi, if_pos hi]; rfl
    · rw [if_neg hi, if_neg hi]; rfl
  have run := Coupled.run (κ := 1) (δ := 0) (c := fun _ => 0) (Inv := fun _ (a : Config (D.schemeWith (D.codeStep O)) × List D.Last) (b : D.Noted) =>
      D.Link O a.1 b.1 b.2.1 ∧ D.Kept d.2 a.2 b) le_rfl
    (fun x s t n _ hs => by simpa using D.noted_coupled O hP x s.1 s.2 t hs.1 hs.2) (p := A v) (n := 0)
    (by induction A v with
      | ret a => trivial
      | draw l k ih => exact fun b => ih b
      | ask x k ih => exact ⟨le_rfl, fun r => ih r⟩)
    (s := (⟨⟨d.1, C.toList.map .corrupt⟩, fun i => D.machine (d.2 i).secrets, ()⟩, [])) (t := start) ⟨D.link_start O hd C, fun _ => rfl, nofun⟩
  refine le_of_eq_of_le (congrArg (mean · _) ((congrArg (Common.fixed O) (serve_via ..)).trans (fixed_serve O _ _ _))) (le_of_le_of_eq ?_
    ((mean_map ..).symm.trans (congrArg (mean · _) eM.symm)))
  refine (run _ (fun a => mean (Common.fixed O (Release.goal D.F D.T D.N a.2.2.2 a.1 a.2.2.1)) ind) (fun a => mean_le_one _ fun _ => ind_le_one _)
    fun a b ⟨e, _, h, k⟩ => ?_).trans_eq (by simp)
  rw [Release.goal, fixed_forged, fixed_forged, h.pub, e, mean_map, mean_map]
  refine mean_mono _ fun x _ => ind_mono fun ⟨⟨u, q⟩, n⟩ => ⟨⟨u, D.protects O h _ _ q⟩, fun y z => D.new4 O h _ _ _ (fun c r ⟨fin, run, st, m⟩ => ?_)
    (n (y.1, byParty y.2.1, valuesBytes y.2.2) (z.1.view, z.1.attempt))⟩
  obtain ⟨x, bs, m', o⟩ := k.2 c run z m
  exact ⟨D.finished_of O h y c r fin, run, x, bs, D.startedM_of O h c run _ (by simp [dummy]) st, m', o⟩
theorem released_le (hP : Parties) (C : Finset Party) (A : D.Attacker) : D.forgeReleasedAt C A O ≤
    (Env.fixed O).Pr (Release.play D.F D.T D.N C (D.relay A) >>= fun r => Release.goal D.F D.T D.N r.2.2 r.1 r.2.1) := by
  unfold forgeReleasedAt Env.Pr
  simp only []
  rw [Env.law_fixed, Env.law_fixed]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  have eP : Common.fixed O (Release.play D.F D.T D.N C (D.relay A)) = (Common.fixed O (deal D.F D.T D.N)).bind fun d =>
      Common.fixed O ((D.relay A (d.1, fun i => if i ∈ C then some (d.2 i) else none)).serve (Release.answer D.F D.T D.N)
        (⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩, [])) := by
    simp only [Release.play, Common.Threshold.Witness.fixed_bind]
    rw [show (scheme D.F D.T D.N).setup = (fun d => (d.1, d.2, ())) <$> deal D.F D.T D.N from rfl]
    refine (congrArg (fun p => PMF.bind p _) (fixed_map' O _ _)).trans ?_
    refine (PMF.bind_map (Common.fixed O (deal D.F D.T D.N))
      (fun d => ((d.1, d.2, ()) : Table × (Party → State D.E) × (scheme D.F D.T D.N).Shared)) _).trans ?_
    congr 1
  rw [← mean_ind_true, ← mean_ind_true]
  simp only [Common.Threshold.Witness.fixed_bind, eP, mean_bind]
  exact mean_mono _ fun d hd => D.released_from O hP C A (D.dealt_of O hd)
end Deployment
theorem carriedAtRelease_of (h : Parties) : CarriedAtRelease := fun D C A =>
  ⟨fun O => D.released_le O h C A, measurable_pr_oracle _, integral_pr_oracle _⟩
theorem unforgeableAtRelease_of (h : Parties) : UnforgeableAtRelease := by
  intro D C ε A qH M hC hε hE hA B
  obtain ⟨h1, h2, h3⟩ := carriedAtRelease_of h D C A
  obtain ⟨-, -, -, h4, h5⟩ := carried_of h D .opened C A
  have : IsProbabilityMeasure tables := by unfold tables; infer_instance
  refine ⟨_, Integrable.of_bound h2.aestronglyMeasurable 1 (.of_forall fun O => ?_), h1, h3.le.trans
    (unforgeable_at_release D.E D.F D.T D.N C ε _ qH M D.sizes.2.1 D.sizes.2.2 hC hε hE fun x =>
      ⟨(h4 qH (fun v => (hA v).1) x).law, (h5 M (fun v => (hA v).2) x).law⟩)⟩
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_trans (by norm_num) (Env.pr_nonneg _ _), Env.pr_le_one _ _⟩
theorem atReleaseWith (h : Parties) {x y} (w : Release.UnforgeableWith x y) : AtReleaseWith x y := by
  intro D C ε A qH M hC hε hE hA B
  obtain ⟨h1, h2, h3⟩ := carriedAtRelease_of h D C A
  obtain ⟨-, -, -, h4, h5⟩ := carried_of h D .opened C A
  have : IsProbabilityMeasure tables := by unfold tables; infer_instance
  refine ⟨_, Integrable.of_bound h2.aestronglyMeasurable 1 (.of_forall fun O => ?_), h1, h3.le.trans
    (w D.E D.F D.T D.N C ε _ qH M D.sizes.2.1 D.sizes.2.2 hC hε hE fun x =>
      ⟨(h4 qH (fun v => (hA v).1) x).law, (h5 M (fun v => (hA v).2) x).law⟩)⟩
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_trans (by norm_num) (Env.pr_nonneg _ _), Env.pr_le_one _ _⟩
theorem fromStandardAtRelease_of (h : Parties) : FromStandardAtRelease := fun x u =>
  ⟨fun y v => atReleaseWith h ((release_from_standard x u).1 y v).1, fun p q S a b => atReleaseWith h ((release_from_standard x u).2 p q S a b)⟩
/-- The two counts, on one run with the record. -/
theorem both_counts (D : Deployment) (C A O) : ∃ p : PMF (Prop × Prop), D.forgeAt .answered C A O = (mean p fun x => ind x.1).toReal ∧
    D.forgeReleasedAt C A O = (mean p fun x => ind x.2).toReal ∧ (∀ x ∈ p.support, x.1 → x.2) ∧
    ∀ d ∈ (Common.fixed O (deal D.F D.T D.N)).support, ∀ r ∈ (Common.fixed O (D.recorded (D.codeStep O) C A d)).support,
      ∀ b ∈ (Common.fixed O ((D.modelWith (D.codeStep O)).valid r.2.1.log 4 r.1)).support, (b ∧ D.Unsigned _ .answered r.2.1.log r.1,
        b ∧ ∀ y z, (D.modelWith _).New r.2.1.log (D.Released _ d.2 r.2.2 r.2.1.log y z) true 4 r.1) ∈ p.support := by
  refine ⟨(Common.fixed O (deal D.F D.T D.N)).bind fun d => (Common.fixed O (D.recorded (D.codeStep O) C A d)).bind fun r =>
    (Common.fixed O ((D.modelWith (D.codeStep O)).valid r.2.1.log 4 r.1)).map fun b => (b ∧ D.Unsigned _ .answered r.2.1.log r.1,
      b ∧ ∀ y z, (D.modelWith _).New r.2.1.log (D.Released _ d.2 r.2.2 r.2.1.log y z) true 4 r.1), ?_, ?_, fun x m => ?_, fun d hd r hr b hb =>
      (PMF.mem_support_bind_iff ..).2 ⟨d, hd, (PMF.mem_support_bind_iff ..).2 ⟨r, hr, (PMF.mem_support_map_iff ..).2 ⟨b, hb, rfl⟩⟩⟩⟩
  · unfold Deployment.forgeAt Model.adv Env.Pr
    simp only []
    rw [Env.law_fixed, ← mean_ind_true]
    simp only [Model.game, Model.play, Common.Threshold.Witness.fixed_bind, mean_bind, mean_map]
    refine congrArg _ ((congrArg (mean · _) (Deployment.fixed_map' O _ _)).trans ((mean_map ..).trans (congrArg _ (funext fun d => ?_))))
    have e := _root_.Graupel.Out.serve_onto (H := fun x (g : Config (D.schemeWith (D.codeStep O)) × List D.Last) =>
        (fun r => (r.1, r.2, D.lasts _ g.1 x r.1 ++ g.2)) <$> (D.modelWith _).answer x g.1) (h := (D.modelWith _).answer) Prod.fst
      (fun x s => (Functor.map_map ..).trans (id_map _))
      ((A (d.1, fun i => if i ∈ C then some (D.machine (d.2 i).secrets) else none)).via (D.pass _))
      (⟨⟨d.1, C.toList.map .corrupt⟩, fun i => D.machine (d.2 i).secrets, ()⟩, [])
    refine ((congrArg (mean · _) ((congrArg (Common.fixed O) e.symm).trans (Deployment.fixed_map' O _ _))).trans (mean_map ..)).trans
      (congrArg _ (funext fun r => ?_))
    simp only [Deployment.goal, Model.forged, Common.Threshold.Witness.fixed_bind, mean_bind, fixed_pure, mean_pure]
  · unfold Deployment.forgeReleasedAt Env.Pr
    simp only []
    rw [Env.law_fixed, ← mean_ind_true]
    simp only [Model.forged, Common.Threshold.Witness.fixed_bind, mean_bind, mean_map, fixed_pure, mean_pure]
  obtain ⟨d, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨r, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact .imp_right fun n y z k l ⟨q, own, enough, all, exact⟩ => n y k l ⟨q, own, enough.trans (card_le_card fun c m =>
    mem_filter.2 ((mem_filter.1 m).imp_right (.imp_left (·.1)))), fun c m u => (all c m u).1, exact⟩
theorem laterAtRelease (D : Deployment) (C A O) : D.forgeAt .answered C A O ≤ D.forgeReleasedAt C A O := by
  obtain ⟨p, a, b, le, -⟩ := both_counts D C A O
  rw [a, b]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_ind_le_one ..)) (mean_mono _ fun x m => ind_mono (le x m))
def Each (D : Deployment) (O : Table') (p : Party → State D.E) (l : List D.Last) : Prop :=
  ∀ e ∈ l, ∃ q hd hi, q = (p e.1).secrets ∧ ∃ t rid view live batch, (D.setting O q hd hi).Told e.2.2.1 (.told t rid view live) batch
theorem left_support {α β : Type} {Rel : α → β → Prop} {p : PMF α} {q : PMF β} (c : Coupled Rel 1 0 p q) :
    Coupled (fun a b => Rel a b ∧ a ∈ p.support) 1 0 p q := fun F F' h1 h => by
  refine le_of_eq_of_le ?_ (c (fun a => if a ∈ p.support then F a else 0) F' (fun a => by split_ifs; exacts [h1 a, zero_le])
    fun a b r => by split_ifs with m; exacts [h a b ⟨r, m⟩, zero_le])
  exact le_antisymm (mean_mono _ fun a m => (if_pos m).ge) (mean_mono _ fun a m => (if_pos m).le)
theorem step_stands (D : Deployment) (O : Table') (hP : Parties) {p : Party → State D.E} (x : D.Moves) (gC lC) (u : D.Noted)
    (h : D.Link O gC u.1 u.2.1) (k : D.Kept p lC u) (s : Each D O p lC) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (D.Link O r.2.1 r'.2.1 r'.2.2.1 ∧ D.Kept p r.2.2 r'.2) ∧ Each D O p r.2.2) 1 0
      (D.notedC O x (gC, lC)) (D.notedM O x u) := by
  refine (Coupled.right_support (left_support (D.noted_coupled O hP x gC lC u h k))).mono
    (fun a b ⟨⟨⟨e, l, k'⟩, ma⟩, mb⟩ => ⟨e, ⟨l, k'⟩, ?_⟩) le_rfl le_rfl
  rw [D.notedC_eq] at ma
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ma
  intro en men
  rcases List.mem_append.1 men with men | men
  swap
  · exact s en men
  obtain ⟨rep, g'⟩ := r
  rcases x with z | ⟨i, run, x⟩ | i | ⟨_, y⟩
  · cases men
  rotate_left
  · cases men
  · exact y.elim
  rcases x with c | _ | y
  · cases men
  · cases men
  rcases rep with _ | ⟨_ | m, n⟩
  · cases men
  · cases men
  have hon : ¬ u.1.corrupt i := fun bad => by
    rw [Deployment.notedM, show D.host (.step i run (.inr (some y))) u.1 = pure (none, u.1) from if_pos bad] at mb
    cases (PMF.mem_support_pure_iff ..).1 mb
    cases e
  have hp := h.parties i hon
  simp only [Deployment.added, Deployment.lasts] at men
  obtain ⟨st, hm⟩ : ∃ st, (gC.state i).run run = .told st := by
    cases hm : (gC.state i).run run <;> simp_all
  rw [hm] at men
  cases List.mem_singleton.1 men
  have hi : (u.2.1.state i : State D.E).secrets.id.val < D.N := by
    by_contra q
    have := ((hp.outside (not_lt.1 q)).1 run).1
    rw [hm] at this
    cases this
  have held := hp.runs run hi
  rw [hm] at held
  cases ph : u.1.run i run <;> rw [ph] at held <;> simp only [Deployment.HeldRel] at held
  obtain ⟨view, live, was, -, -, told⟩ := held
  rw [was] at told
  exact ⟨_, hp.dealt, hi, k.1 i, _, _, view, live, _, told⟩
theorem stands (hP : Parties) (D : Deployment) (O : Table') (C : Finset Party) (A : D.Attacker) (d) (hd : d ∈ (Common.fixed O (deal D.F D.T D.N)).support) :
    let f := D.step (D.X O)
    mean (Common.fixed O (((A (d.1, fun i => if i ∈ C then some (D.machine (d.2 i).secrets) else none)).via (D.pass f)).serve
      (fun x g => (fun r => (r.1, r.2, D.lasts f g.1 x r.1 ++ g.2)) <$> (D.modelWith f).answer x g.1)
      ((⟨⟨d.1, C.toList.map .corrupt⟩, fun i => D.machine (d.2 i).secrets, ()⟩ : Config (D.schemeWith f)), [])))
      (fun r => ind (¬ Each D O d.2 r.2.2)) ≤ 0 := by
  intro f
  let start : D.Noted := (⟨fun i => (if i ∈ C then some (d.2 i) else none).isSome, [], fun _ _ => .idle, fun _ _ => none, D.file d.1⟩,
    ⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩, [])
  let v : Table × (Party → Option D.Machine) := (d.1, fun i => if i ∈ C then some (D.machine (d.2 i).secrets) else none)
  have run := Coupled.run (κ := 1) (δ := 0) (c := fun _ => 0) (Inv := fun _ (a : Config (D.schemeWith (D.codeStep O)) × List D.Last) (b : D.Noted) =>
      (D.Link O a.1 b.1 b.2.1 ∧ D.Kept d.2 a.2 b) ∧ Each D O d.2 a.2) le_rfl
    (fun x s t n _ hs => by simpa using step_stands D O hP x s.1 s.2 t hs.1.1 hs.1.2 hs.2) (p := A v) (n := 0)
    (by induction A v with
      | ret a => trivial
      | draw l k ih => exact fun b => ih b
      | ask x k ih => exact ⟨le_rfl, fun r => ih r⟩)
    (s := (⟨⟨d.1, C.toList.map .corrupt⟩, fun i => D.machine (d.2 i).secrets, ()⟩, [])) (t := start)
    ⟨⟨D.link_first O hd C, fun _ => rfl, nofun⟩, nofun⟩
  refine le_of_eq_of_le (congrArg (mean · _) ((congrArg (Common.fixed O) (serve_via ..)).trans (fixed_serve O _ _ _))) ?_
  refine (run _ (fun _ => 0) (fun a => ind_le_one _) fun a b ⟨_, _, _, k⟩ => ?_).trans_eq (by simp [mean])
  simp [ind, k]
theorem recordStands (hP : Parties) : RecordStands := fun D O C A d hd r m e me => by
  have := stands hP D O C A d hd
  by_contra no
  have bad : ¬ Each D O d.2 r.2.2 := fun h => by
    obtain ⟨_, _, _, rfl, t, rid, view, live, batch, told⟩ := h e me
    exact no ⟨_, _, t, rid, view, live, batch, told⟩
  have zero := ENNReal.tsum_eq_zero.1 (le_antisymm this zero_le) r
  exact (mul_ne_zero m (by simp [ind, bad])) zero
theorem clearAtRelease : ClearAtRelease := fun C κ T c p state hR hT hp hr i run t rid view live hrun hC x batch told y z => by
  rw [readsAtRelease C state x t rid view live batch told y z]
  refine exists_congr fun v => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun k => and_congr_right fun hk => exists_congr fun v' => and_congr_right fun _ => ?_
  obtain ⟨-, -, ⟨α, hα⟩, all⟩ := release_decrypts C.E κ T c p state hR hT hp hr i run t rid view live hrun z.2 k hk
  rw [hC]
  exact ⟨fun o β hβ => (all β hβ v').1 o, fun h => (all α hα v').2 (h α hα)⟩
theorem countsAtRelease (h : Parties) : CountsAtRelease := fun D C A qH M hA => by
  obtain ⟨-, -, -, h4, h5⟩ := carried_of h D .opened C A
  have b : Bounded D.F D.T D.N (D.relay A) qH M := fun x => ⟨(h4 qH (fun v => (hA v).1) x).law, (h5 M (fun v => (hA v).2) x).law⟩
  exact ⟨b, (costs_at_release D.E D.F D.T D.N C _ qH M b).1, (standard_solvers_at_release D.E D.F D.T D.N C M).1 _ qH b⟩
end Refine.Graupel
