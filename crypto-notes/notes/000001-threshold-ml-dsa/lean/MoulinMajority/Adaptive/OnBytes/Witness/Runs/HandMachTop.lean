import MoulinMajority.Adaptive.OnBytes.Witness.Runs.HandMachArc
import MoulinMajority.Adaptive.OnBytes.Witness.Runs.HandMachStep
import MoulinMajority.Adaptive.OnBytes.Witness.Run.MachTop
import MoulinMajority.Witness.ResharingOnBytes.MSFirst
/-! # The lower part of the game with falls as a machine below the static wire, for two committees -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs.Hand
open Classical Finset Function Shared.Games Common Moulin.Proof
open MoulinMajority.ByteMove.Hand (Tri Sit Streams Plain namedOf Nice tK tH mark Low2 Marked Keys)
open MoulinMajority.ByteMove.Hand.Mach (streams2 gs2 prf2_run serve_wide third_byte read_const mark_lead mark_length lead_encode act_tK)
open MoulinMajority.Approvals (Does)
variable (S : Streams) (g : MoulinMajority.Oracles) (h : Bytes → Dig)

structure Mst where (z : MoulinMajority.GameState Tri) (lo : (Lows kit).σ) (mover : Sit) (n : ℕ) (o : List (Party six × Task six × ℕ))
def Mst.stand (s : Mst) : Stand six := standAt s.z s.n s.o
def Mst.low (s : Mst) : Below := (((), s.stand), s.lo)
def Mst.armed (s : Mst) : Prop := s.lo.1.owner.isSome
def Mst.just (s : Mst) : Prop := s.lo.1.pos = 0 ∧ s.lo.1.u = fun _ => .ofNat 256 (phase s.z)
def Mst.room (s : Mst) : ℕ := if s.lo.2.down = [] then 128 - s.lo.2.made.length else 0
def Mst.name (s : Mst) (i : ℕ) : Bytes := s.lo.1.names.getD i []
def Mst.named (s : Mst) (i : ℕ) : Prop := (s.name i).length = 64
def Pre (s s' : Mst) : Prop := s.lo.1.names <+: s'.lo.1.names
theorem Pre.keep {s s' : Mst} (p : Pre s s') (i : ℕ) (hi : s.named i) : s'.named i ∧ s'.name i = s.name i := by
  have lt : i < s.lo.1.names.length := by
    by_contra hc
    unfold Mst.named Mst.name at hi
    rw [List.getD_eq_default _ _ (by omega)] at hi
    simp at hi
  obtain ⟨t, ht⟩ := p
  have e : s'.name i = s.name i := by unfold Mst.name; rw [← ht, List.getD_append _ _ _ _ lt]
  exact ⟨by unfold Mst.named; rw [e]; exact hi, e⟩
theorem Pre.le {s s' : Mst} (p : Pre s s') : s.named ≤ s'.named := fun i hi => (p.keep i hi).1
structure acts (q : Vault six) (s : Mst) (r : q.Reply) (s' : Mst) : Prop where
  mem : (r, s'.low) ∈ (fixed (machTab S g h) (raise (handler kit q s.low))).support
def Sec (x : SecretCall six) (s : Mst) (y : x.Reply) (s' : Mst) : Prop :=
  (∀ u, acts S g h (.sec x u) s y s') ∧ s'.mover = s.mover ∧ s'.z = s.z ∧ (s.armed → s'.armed)
def secAct : (x : MoulinMajority.SecretCall Tri) → Mst → x.Reply → Mst → Prop
  | .ask f, s, y, s' => Sec S g h (.ask f) s y s' | .hash x, s, y, s' => Sec S g h (.hash x) s y s'
  | .source, s, _, s' => Sec S g h (.source s.mover) s () s' ∧ s'.armed ∧ s'.just
  | .nonce, s, y, s' => Sec S g h .nonce s y s' ∧ (s.just → y = nonceAt (phase s.z))
  | .seed, s, y, s' => Sec S g h .seed s y s' | .enc x, s, y, s' => s.armed → Sec S g h (.enc x) s y s'
  | .pair i ct n a b, s, y, s' => Sec S g h (.pair i ct n a b) s y s' | .run n a, s, y, s' => Sec S g h (.run n a) s y s' ∧ s'.name y = mark a
  | .tag n a, s, y, s' => Sec S g h (.tag n a) s y s' | .check n a τ, s, y, s' => Sec S g h (.check n a τ) s y s'
  | .commitHash n b a, s, y, s' => Sec S g h (.commitHash n b a) s y s'
  | _, _, _, _ => True
abbrev upStep (l : MoulinMajority.Link Tri) (r : MoulinMajority.Broadcast Tri) (p : MoulinMajority.Private Tri) (rid : Option (SessionId six)) (wide : Option ℕ) : Vault six :=
  .step (upLink (G := six) l rid wide) (upB r) (upP p)
def IsKey (t : MoulinMajority.Task Tri) : Prop := ∃ ρ, t = .keygen ρ
def act₁ : (x : MoulinMajority.Vault Tri) → Mst → x.Reply → Mst → Prop
  | .ora x, s, y, s' => y = g x ∧ s' = s
  | .count, s, y, s' => y = s.z.1.runs.length ∧ s' = s
  | .look, s, y, s' => y = (s.z.2.runs.map (·.log.head?.elim .other (·.1.step)), s.z.2.stored.map fun y => (y.1, y.2.1)) ∧ s' = s
  | .start j t, s, y, s' => Does g (.start j t) s.z y s'.z ∧ s'.lo = s.lo ∧ s'.mover = j ∧ s'.n = s.n ∧ s'.o = s.o
  | .sign e ts m, s, y, s' => ∀ b, y = .sent b → acts S g h (.sign e ts m) s (.sent (upM b)) s'
  | .audit l b, s, y, s' => ∀ rid wide, acts S g h (.audit (upLink (G := six) l rid wide) (upM b)) s y s'
  | .step l r p, s, y, s' => ∀ rid, (¬ (l.n = 23 ∧ IsKey l.task) → ∀ wide, WideOk (G := six) l wide →
      acts S g h (upStep l r p rid wide) s (upR y) s') ∧
    (l.n = 23 → IsKey l.task → ∃ s₁ s₂ x, acts S g h (.sec (.source l.party)) s () s₁ ∧ acts S g h (.sec .seed) s₁ x s₂ ∧ s₂.stand = s.stand ∧
      acts S g h (upStep l r p rid (some x)) s₂ (upR y) s')
  | .sec x _, s, y, s' => secAct S g h x s y s'
  | _, _, _, _ => True
def act₀ (x : MoulinMajority.Vault Tri) (s : Mst) (y : x.Reply) (s' : Mst) : Prop := act₁ S g h x s y s' ∧ Pre s s'
variable {S g h}
theorem acts_of {q : Vault six} {s s' : Mst} {r} (u : VWalk kit (machTab S g h) (s.stand, s.lo) (Vault.answer false q) r (s'.stand, s'.lo)) :
    acts S g h q s r s' := ⟨handler_of_vwalk kit _ q _ _ r _ _ u⟩
theorem Has.sec {s : Mst} {x n P} (u : Has S g h s.lo x n P) : ∃ y s', Sec S g h x s y s' ∧ Pre s s' ∧ s'.z = s.z ∧ s.room ≤ s'.room + n ∧ P y s'.lo.1.names := by
  obtain ⟨y, lo', a, b, p, c, d, e⟩ := u
  refine ⟨y, { s with lo := lo' }, ⟨fun _ => acts_of (a.walk _), rfl, rfl, fun o => ?_⟩, p, rfl, ?_, b⟩
  · unfold Mst.armed at *; rwa [c]
  · simp only [Mst.room, d]; split_ifs <;> omega
theorem source_acts (s : Mst) (j : Sit) (v) (u) : acts S g h (.sec (.source j) u) s () { s with lo := (sourced S { s.lo.1 with owner := some j } v, s.lo.2) } :=
  acts_of (Gives.walk (x := .source j) (gives_source _ _ v) _)
def isEnc (x : MoulinMajority.SecretCall Tri) : Bool := x matches .enc _
variable (hsrc : ∀ (c : Fin 256) a b, S.gs (label "source") (encode [List.ofFn fun _ : Fin 64 => c, a, b]) = fun _ => c)
  (hrun : ∀ ys, (S.prf (label "run") (encode ys)).read 0 64 = mark ys)
include hsrc hrun in
theorem sec_all (x : MoulinMajority.SecretCall Tri) (u : x.kept = false) (s : Mst) (hr : isEnc x → 0 < s.room) : ∃ y s', secAct S g h x s y s' ∧ Pre s s' ∧ s'.z = s.z ∧
    s.room ≤ s'.room + (if isEnc x then 1 else 0) ∧ Nice h s'.named x y := by
  cases x with
  | hash y => exact (has_hash s.lo y).sec
  | tag n y => exact (has_tag s.lo n y).sec
  | check n y τ => exact (has_check s.lo n y τ).sec
  | run n y =>
    obtain ⟨y, s', a, p, b, c, d⟩ := (has_run (S := S) (g := g) (h := h) s.lo hrun n y).sec
    exact ⟨y, s', ⟨a, d⟩, p, b, c, (congrArg List.length d).trans (mark_length _)⟩
  | pair i ct n x y => exact (has_pair s.lo i ct n x y).sec
  | commitHash n b y => exact (has_commit s.lo n b y).sec
  | ask f =>
    obtain ⟨y, s', a, p, b, c, d⟩ := (has_ask (S := S) (g := g) (h := h) s.lo f).sec
    exact ⟨y, s', a, p, b, c, by cases f <;> exact d⟩
  | nonce =>
    obtain ⟨y, s', a, p, b, c, d, e⟩ := (has_nonce (S := S) (g := g) (h := h) s.lo).sec
    exact ⟨y, s', ⟨a, fun j => by rw [e j.1, j.2, read_const]; rfl⟩, p, b, c, d⟩
  | seed => exact (has_seed s.lo).sec
  | source => exact ⟨(), _, ⟨⟨source_acts s s.mover fun _ => .ofNat 256 (phase s.z), rfl, rfl, fun _ => rfl⟩, rfl, rfl, hsrc _ _ _⟩, List.prefix_rfl, rfl, le_rfl, trivial⟩
  | enc e =>
    by_cases a : s.armed
    · have r := hr rfl
      unfold Mst.room at r
      split_ifs at r with d
      · obtain ⟨y, s', b, c⟩ := (has_enc (S := S) (g := g) (h := h) s.lo e a d (by omega)).sec
        exact ⟨y, s', fun _ => b, c⟩
      · cases r
    · exact ⟨some (List.replicate 1568 0, 0), s, fun b => (a b).elim, List.prefix_rfl, rfl, Nat.le_succ _, _, rfl, List.length_replicate⟩
  | hedge y n => exact ⟨(), s, trivial, List.prefix_rfl, rfl, le_rfl, trivial⟩
  | outside _ _ _ | refused _ _ => exact ⟨[], s, trivial, List.prefix_rfl, rfl, le_rfl, trivial⟩
  | onlinePad _ _ _ | draws _ _ | dither _ _ _ | wideMask | disclose _ _ => cases u
def machLow (g : MoulinMajority.Oracles) (h : Bytes → Dig)
    (hsrc : ∀ (c : Fin 256) a b, S.gs (label "source") (encode [List.ofFn fun _ : Fin 64 => c, a, b]) = fun _ => c)
    (hrun : ∀ ys, (S.prf (label "run") (encode ys)).read 0 64 = mark ys) : Low2 Mst g h where
  act := act₀ S g h
  core := (·.z)
  room := Mst.room
  named := Mst.named
  picks := False
  ora _ _ := ⟨⟨rfl, rfl⟩, List.prefix_rfl⟩
  count _ := ⟨⟨rfl, rfl⟩, List.prefix_rfl⟩
  look _ := ⟨_, ⟨⟨rfl, rfl⟩, List.prefix_rfl⟩, List.length_map _, rfl⟩
  start j _ s _ z d := ⟨{ s with z := z, mover := j }, ⟨⟨d, rfl, rfl, rfl, rfl⟩, List.prefix_rfl⟩, rfl, rfl, le_rfl⟩
  wave e ts m s y z d := by
    by_cases c : ∃ b, y = .sent b
    · obtain ⟨b, rfl⟩ := c
      obtain ⟨n', o', w⟩ := bare_sign (S := S) (h := h) s.lo s.z z s.n s.o d
      exact ⟨{ s with z := z, n := n', o := o' }, ⟨fun b' e => by cases e; exact acts_of w, List.prefix_rfl⟩, rfl, rfl, le_rfl⟩
    · exact ⟨{ s with z := z }, ⟨fun b e => (c ⟨b, e⟩).elim, List.prefix_rfl⟩, rfl, rfl, le_rfl⟩
  audit l b s := ⟨((l.audited.sort (· ≤ ·)).map fun c => s.lo.1.names.getD (l.seeds.getD c 0) []).flatten, s, ⟨fun rid wide => acts_of (arc_audit s.stand s.lo (upLink (G := six) l rid wide) (upM b)), List.prefix_rfl⟩, rfl, rfl, le_rfl⟩
  sec x u s hr := by
    obtain ⟨y, s', a, p, b, c, d⟩ := sec_all (g := g) (h := h) hsrc hrun x u s (by cases x <;> exact hr)
    exact ⟨y, s', ⟨a, p⟩, b, by cases x <;> exact c, p.le, d⟩
  fresh e := e.elim
  name := Mst.name
  run _ _ _ _ _ _ a := a.1.2
  keep _ _ _ _ a := a.2.keep
  seen _ := ⟨⟨rfl, rfl⟩, List.prefix_rfl⟩
  fn x s := ⟨⟨fun _ => acts_of (Gives.walk (x := .ask (.hash x)) (lo := s.lo) (lo' := s.lo) ((PMF.mem_support_pure_iff _ _).2 rfl) _), rfl, rfl, id⟩, List.prefix_rfl⟩
theorem look_acts (s : Mst) : acts S g h .look s ((s.stand.s.runs.map (·.log.head?.elim .other (·.1.step))),
    s.stand.s.stored.map fun y => (y.1, y.2.1)) s := ⟨(PMF.mem_support_pure_iff _ _).2 rfl⟩
theorem look_only {s : Mst} {v} (u : acts S g h .look s v s) : v = ((s.stand.s.runs.map (·.log.head?.elim .other (·.1.step))),
    s.stand.s.stored.map fun y => (y.1, y.2.1)) := congrArg (·.1) ((PMF.mem_support_pure_iff _ _).1 u.mem)
theorem count_acts (s : Mst) : acts S g h .count s s.z.1.runs.length s := by
  have a : acts S g h .count s s.stand.w.runs.length s := ⟨(PMF.mem_support_pure_iff _ _).2 rfl⟩
  exact (List.length_map _ : s.stand.w.runs.length = s.z.1.runs.length) ▸ a
theorem look_up (s : MoulinMajority.State (six.static ∅)) : ((s.up.runs.map (·.log.head?.elim Step.other (·.1.step))), s.up.stored.map fun y => (y.1, y.2.1)) =
    ((s.runs.map (·.log.head?.elim .other (·.1.step))).map MoulinMajority.Step.up, (s.stored.map fun y => (y.1, y.2.1)).map fun x => (x.1, x.2.up)) := by
  simp only [up_runs, up_stored, List.map_map, comp_def, upOnline, MoulinMajority.Run.up, List.head?_map, Prod.mk.injEq, and_true]
  refine List.map_congr_left fun a _ => ?_
  cases a.log.head? <;> rfl
theorem sec_tied {x : MoulinMajority.SecretCall (S0 six)} {s : Mst} {y s' x' y'} (u') (a : secAct S g h x s y s') (r : SecRel (G := six) s.mover x y x' y') (e : isEnc x → s.armed) :
    Sec S g h x' s y' s' ∧ (x = .source → s'.armed ∧ s'.just) ∧ acts S g h (.sec x' u') s y' s' := by
  cases r with
  | source => exact ⟨a.1, fun _ => a.2, a.1.1 _⟩
  | enc => exact ⟨a (e rfl), nofun, (a (e rfl)).1 _⟩
  | nonce => exact ⟨a.1, nofun, a.1.1 _⟩
  | run => exact ⟨a.1, nofun, a.1.1 _⟩
  | _ => exact ⟨a, nofun, a.1 _⟩
theorem tied_look (s : Mst) : acts S g h .look s ((s.z.2.runs.map (·.log.head?.elim MoulinMajority.Step.other (·.1.step))).map MoulinMajority.Step.up,
    (s.z.2.stored.map fun y => (y.1, y.2.1)).map fun x => (x.1, x.2.up)) s := (congrArg (acts S g h .look s · s) (look_up s.z.2)).mp (look_acts s)
theorem tied : Tied (G := six) (act₀ S g h) (acts S g h) (·.mover) (fun s => phase s.z) fun n y => y = nonceAt n := by
  refine ⟨?_, ?_, ?_, fun j t s b s' a => ⟨?_, a.1.2.2.1, ?_⟩, fun e ts m s b s' a => a.1 b rfl, fun l b s y s' rid wide a => a.1 rid wide,
    ⟨Mst.armed, Mst.just, fun x u s y s' x' y' u' a r e => ?_, fun u s y s' a j => a.1.2 j⟩,
    fun l r p s y s' rid wide a n w => (a.1 rid).1 (fun ⟨c, ρ, e⟩ => n ⟨c, by revert e; generalize l.task = t; rintro rfl; rfl⟩) wide w, fun l r p s y s' rid a n k => ?_⟩
  · rintro x s _ _ ⟨⟨rfl, rfl⟩, -⟩; exact ⟨rfl, acts_of (bare_ora _ x _)⟩
  · rintro s _ _ ⟨⟨rfl, rfl⟩, -⟩; exact ⟨rfl, count_acts _⟩
  · rintro s _ _ ⟨⟨rfl, rfl⟩, -⟩; exact ⟨rfl, tied_look _⟩
  · obtain ⟨⟨d, e1, -, e2, e3⟩, -⟩ := a
    refine acts_of ?_
    unfold Mst.stand
    rw [e1, e2, e3]
    exact bare_start s.lo s.z s'.z s.n s.o d
  · show phase _ = phase _
    unfold phase
    rw [start_keeps s.z s'.z a.1.1]
  · have b := sec_tied u' a.1 r (by cases r <;> exact e)
    exact ⟨b.2.2, b.1.2.1, congrArg phase b.1.2.2.1, fun o => o.elim b.1.2.2.2 fun c => (b.2.1 (by cases r <;> first | rfl | cases c)).1,
      fun c => (b.2.1 (by cases r <;> first | rfl | cases c)).2⟩
  · obtain ⟨s₁, s₂, x, b, c, e, d⟩ := (a.1 rid).2 n (by revert k; cases l.task <;> intro k <;> first | exact ⟨_, rfl⟩ | cases k)
    exact ⟨s₁, s₂, x, b, c, fun v u => by rw [look_only u, ← e]; exact look_acts _, d⟩
/-- The safe after a seed at the head of a stream. -/
def seeded (s : Safe six) : Safe six := { s with pos := s.pos + 64, names := s.names ++ [s.u.read s.pos 64], namesOf := s.namesOf ++ [s.owner] }
theorem seed_acts (s : Mst) (hp : s.lo.1.pos = 0) (u) : acts S g h (.sec .seed u) s s.lo.1.names.length { s with lo := (seeded s.lo.1, s.lo.2) } := by
  refine acts_of (Gives.walk (x := .seed) ?_ _)
  have a : Gives S g h (Safe.next true s.lo.1 64) s.lo.2 _ (_, s.lo.2) := (next_in s.lo.1 64 (by omega)).symm ▸ Gives.ret _ _ _
  exact a.map _
theorem first_mem (tab : Tab kit) (x : Sit → Dig) : ((fun h => (kit.K.gen (x h)).1, ((({ pk := fun h => (kit.K.gen (x h)).1 } : Wires six), (), Stand.init),
    ({} : Safe six), ({ seeds := x } : Ring six))) : (Party six → Bytes) × St kit) ∈ (fixed tab (raise ((Γ kit).first ()))).support :=
  (PMF.mem_support_bind_iff _ _ _).2 ⟨x, by rw [PMF.support_uniformOfFintype]; trivial, (PMF.mem_support_pure_iff _ _).2 rfl⟩
variable {l : MoulinMajority.Link Tri} {r p e y} {z z' : MoulinMajority.GameState Tri}
theorem late_acts (he : l.runBelow = .inr e) (m : Mst) (d : (y, z') ∈ (fixed g ((MoulinMajority.StepCall.next e r p).answer m.z)).support) (rid wide) :
    acts S g h (upStep l r p rid wide) m (upR y) { m with z := z' } := by
  have e' : Vault.answer false (upStep l r p rid wide) = bare (.next e (upB r) (upP p)) := by
    simp only [Vault.answer, upLink, he, Sum.elim_inr]
  exact acts_of (e' ▸ bare_late m.lo m.z z' m.n m.o d)
theorem early_walk (he : l.runBelow = .inl e) (h2 : l.seeds = []) {v N} (n o)
    (d : (y, z') ∈ (fixed g ((MoulinMajority.StepCall.reply e r { p with named := N } 0 v).answer z)).support) (lo : (Lows kit).σ) (rid wide)
    (arcs : ∃ nl, VWalk kit (machTab S g h) (standAt z n o, lo) (stepArcs (upLink (G := six) l rid wide)) nl (standAt z n o, lo) ∧
      (fun i => nl.lookup i) = fun i => (N i).map upPair)
    (hv : v = wide.elim 0 fun x => MoulinMajority.wideOf fun c => S.gs (label "draw") (encode [lo.1.names.getD x [], text "wide", le 2 c])) :
    VWalk kit (machTab S g h) (standAt z n o, lo) (Vault.answer false (upStep l r p rid wide)) (upR y) (standAt z' n o, lo) := by
  obtain ⟨nl, a, b⟩ := arcs
  have u := bare_early (S := S) (h := h) lo z z' n o d
  rw [vault_step (l := upLink (G := six) l rid wide) _ _ e he h2]
  refine vw_bind a ?_
  rw [b]
  subst hv
  cases wide
  exacts [u, vw_bind (arc_wide _ _ _) u]
theorem lead_of {m : Mst} (hr : l.sid.length = 64) (mk : Marked (machLow g h hsrc hrun) m l) {i} (hi : i ∈ l.task.partners l.party) (rid wide) :
    Lead m.lo (upLink (G := six) l rid wide) i := by
  have e : m.lo.1.names.getD (l.runs i) [] = _ := (mk i hi).2
  exact ⟨(mk i hi).1, by show (m.lo.1.names.getD (l.runs i) []).getD 0 0 = l.sid.getD 0 0; rw [e, mark_lead, lead_encode _ hr]⟩
theorem getD_head (l : List (Fin 256)) : l.getD 0 0 = l.headD 0 := by cases l <;> rfl

theorem machine : Machine := fun g T rid₁ rid₂ wd h hP hw hne => by
  obtain ⟨v, hv⟩ := serve_wide g T ((List.ofFn rid₂).headD 0) wd hw
  let S := streams2 T ((List.ofFn rid₂).headD 0) v
  have hrun : ∀ ys, (S.prf (label "run") (encode ys)).read 0 64 = mark ys := prf2_run T ((List.ofFn rid₂).headD 0)
  have hsrc (c : Fin 256) (a b) : S.gs (label "source") (encode [List.ofFn fun _ : Fin 64 => c, a, b]) = fun _ => c := by
    have e : S.gs = gs2 T ((List.ofFn rid₂).headD 0) v := rfl
    rw [e, gs2, if_pos rfl, third_byte]
  refine ⟨Mst, machTab S g h, machLow g h hsrc hrun, acts S g h, (·.mover), Mst.low, mach_fair S g h, tied, fun _ _ _ _ a => a.mem,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩, ⟨_, ⟨.init, ({}, { seeds := MoulinMajority.ByteMove.Hand.triSeed }), ⟨0, by decide⟩, 0, []⟩, first_mem _ MoulinMajority.ByteMove.Hand.triSeed, MoulinMajority.ByteMove.Hand.tri_keys, rfl, show 30 ≤ 128 - 0 by decide⟩,
    fun l r p m e y z he k hn hs h2 hr mk d => ?_, fun l key r p m e y z he k h2 hr mk d => ?_, fun l r p m e y z he d => ?_⟩
  · have len : l.sid.length = 64 := by rw [hr]; simp
    have k' (rid wide) : (upLink (G := six) l rid wide).task = .keygen 0 := congrArg (upT (G := six)) k
    by_cases n : l.n = 23
    · obtain ⟨c, hc⟩ := hv l.party
      rw [if_pos n, if_neg (by omega)] at d
      let m₁ : Mst := { m with lo := (sourced S { m.lo.1 with owner := some l.party } c, m.lo.2) }
      have a := source_acts (S := S) (g := g) (h := h) m l.party c rfl
      have b := seed_acts (S := S) (g := g) (h := h) m₁ rfl rfl
      refine ⟨{ m with z := z, lo := (seeded m₁.lo.1, m.lo.2) }, ⟨fun rid => ⟨fun q => (q ⟨n, _, k⟩).elim, fun _ _ => ⟨_, _, _, a, b, rfl,
        acts_of (early_walk he h2 m.n m.o d _ rid _ ⟨[], arc_none _ _ (show l.n ≠ 1 by omega), rfl⟩ ?_)⟩⟩, List.prefix_append _ _⟩, rfl, le_rfl,
        Pre.le (List.prefix_append _ _)⟩
      simp only [Option.elim_some, seeded, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
      exact (hc m.lo.1.hedge.1 (le 8 m.lo.1.hedge.2)).symm
    · rw [if_neg n] at d
      refine ⟨{ m with z := z }, ⟨fun rid => ⟨fun _ wide w => ?_, fun c => (n c).elim⟩, List.prefix_rfl⟩, rfl, le_rfl, le_rfl⟩
      obtain rfl : wide = none := w.resolve_right fun c => by have := c.2; omega
      refine acts_of (early_walk he h2 m.n m.o d _ rid _ ?_ rfl)
      by_cases h1 : l.n = 1
      · rw [if_pos h1]
        exact arc_all_k _ _ hP (k' rid none) (act_tK ▸ hs) len (by show l.sid.getD 0 0 ≠ _; rw [hr, getD_head]; exact hne) h1 fun o ho =>
          lead_of hsrc hrun len (mk h1) (by rw [k'] at ho; rw [k]; exact ho) rid none
      · rw [if_neg h1]; exact ⟨[], arc_none _ _ h1, rfl⟩
  · have len : l.sid.length = 64 := by rw [hr]; simp
    have k' (rid wide) : (upLink (G := six) l rid wide).task = upT (G := six) (tH key) := congrArg (upT (G := six)) k
    refine ⟨{ m with z := z }, ⟨fun rid => ⟨fun _ wide w => ?_, fun _ ⟨_, c⟩ => by rw [k] at c; cases c⟩, List.prefix_rfl⟩, rfl, le_rfl, le_rfl⟩
    obtain rfl : wide = none := w.resolve_right fun c => by have := c.1; rw [k] at this; cases this
    refine acts_of (early_walk he h2 m.n m.o d _ rid _ ?_ rfl)
    by_cases h1 : l.n = 1
    · rw [if_pos h1]
      exact arc_all_h _ _ (k' rid none) len (by show l.sid.getD 0 0 = _; rw [hr, getD_head]) h1 fun o ho =>
        lead_of hsrc hrun len (mk h1) (by rw [k'] at ho; rw [k]; exact ho) rid none
    · rw [if_neg h1]; exact ⟨[], arc_none _ _ h1, rfl⟩
  · by_cases n : l.n = 23 ∧ IsKey l.task
    · let m₁ : Mst := { m with lo := (sourced S { m.lo.1 with owner := some l.party } 0, m.lo.2) }
      have a := source_acts (S := S) (g := g) (h := h) m l.party 0 rfl
      have b := seed_acts (S := S) (g := g) (h := h) m₁ rfl rfl
      exact ⟨{ m with z := z, lo := (seeded m₁.lo.1, m.lo.2) }, ⟨fun rid => ⟨fun c => (c n).elim, fun _ _ => ⟨_, _, _, a, b, rfl,
        late_acts he { m with lo := (seeded m₁.lo.1, m.lo.2) } d rid _⟩⟩, List.prefix_append _ _⟩, rfl, le_rfl, Pre.le (List.prefix_append _ _)⟩
    · exact ⟨{ m with z := z }, ⟨fun rid => ⟨fun _ wide _ => late_acts he m d rid wide, fun c c' => (n ⟨c, c'⟩).elim⟩, List.prefix_rfl⟩, rfl, le_rfl, le_rfl⟩
end MoulinMajority.Adaptive.OnBytes.Witness.Runs.Hand
