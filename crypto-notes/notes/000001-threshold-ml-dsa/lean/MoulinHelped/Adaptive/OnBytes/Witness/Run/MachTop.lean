import MoulinHelped.Adaptive.OnBytes.Witness.Run.MachArc
import MoulinHelped.Witness.OnBytes.MachSFirst
/-! # The lower part of the game with falls as a machine below the static wire -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness.Run
open Classical Finset Function Shared.Games Common Moulin.Proof
open MoulinHelped.Adaptive.Witness (three)
open MoulinHelped.ByteMove.Run (Tri Sit Streams Plain namedOf Nice triSeed triPk tri_keys streams_exist machH mach_hash_rid)
open MoulinHelped.Approvals (Does)
variable (S : Streams) (g : MoulinHelped.Oracles) (h : Bytes → Dig)

structure Mst where (z : MoulinHelped.GameState Tri) (lo : (Lows kit).σ) (mover : Sit)
def Mst.low (s : Mst) : Below := (((), standOf s.z), s.lo)
def Mst.armed (s : Mst) : Prop := s.lo.1.owner.isSome
def Mst.room (s : Mst) : ℕ := if s.lo.2.down = [] then 128 - s.lo.2.made.length else 0
structure acts (q : Vault three) (s : Mst) (r : q.Reply) (s' : Mst) : Prop where
  mem : (r, s'.low) ∈ (fixed (machTab S g h) (raise (handler kit q s.low))).support
def Sec (x : SecretCall three) (s : Mst) (y : x.Reply) (s' : Mst) : Prop :=
  (∀ u, acts S g h (.sec x u) s y s') ∧ s'.mover = s.mover ∧ (s.armed → s'.armed)
def secAct : (x : MoulinHelped.SecretCall Tri) → Mst → x.Reply → Mst → Prop
  | .ask f, s, y, s' => Sec S g h (.ask f) s y s' | .hash x, s, y, s' => Sec S g h (.hash x) s y s'
  | .source, s, _, s' => Sec S g h (.source s.mover) s () s' ∧ s'.armed | .nonce, s, y, s' => Sec S g h .nonce s y s'
  | .seed, s, y, s' => Sec S g h .seed s y s' | .enc x, s, y, s' => s.armed → Sec S g h (.enc x) s y s'
  | .pair i ct n a b, s, y, s' => Sec S g h (.pair i ct n a b) s y s' | .run n a, s, y, s' => Sec S g h (.run n a) s y s'
  | .tag n a, s, y, s' => Sec S g h (.tag n a) s y s' | .check n a τ, s, y, s' => Sec S g h (.check n a τ) s y s'
  | _, _, _, _ => True
abbrev upStep (l : MoulinHelped.Link Tri) (r : MoulinHelped.Broadcast Tri) (p : MoulinHelped.Private Tri) (rid : Ghost) (wide : Option ℕ) : Vault three :=
  .step (upLink l rid wide) (MoulinHelped.Broadcast.up (C := ∅) r) (MoulinHelped.Private.up (C := ∅) p)
def act₀ : (x : MoulinHelped.Vault Tri) → Mst → x.Reply → Mst → Prop
  | .ora _, _, _, _ => True
  | .count, s, y, s' => y = s.z.1.runs.length ∧ s' = s
  | .look, s, y, s' => y = (s.z.2.runs.map (·.log.head?.elim .other (·.1.step)), s.z.2.stored.map fun y => (y.1, y.2.1)) ∧ s' = s
  | .start j t, s, y, s' => Does g (.start j t) s.z y s'.z ∧ s'.lo = s.lo ∧ s'.mover = j
  | .step l r p, s, y, s' => l.task = .keygen 0 → ∀ rid, (l.n ≠ 23 → ∀ wide, (l.n < 23 → wide = none) →
      acts S g h (upStep l r p rid wide) s (MoulinHelped.Response.up (C := ∅) y) s') ∧
    (l.n = 23 → ∃ s₁ s₂ x, acts S g h (.sec (.source l.party)) s () s₁ ∧ acts S g h (.sec .seed) s₁ x s₂ ∧ s₂.z = s.z ∧
      acts S g h (upStep l r p rid (some x)) s₂ (MoulinHelped.Response.up (C := ∅) y) s')
  | .sec x _, s, y, s' => secAct S g h x s y s'
  | _, _, _, _ => True
variable {S g h}
theorem acts_of {q : Vault three} {s s' : Mst} {r} (u : VWalk kit (machTab S g h) (standOf s.z, s.lo) (Vault.answer false q) r (standOf s'.z, s'.lo)) :
    acts S g h q s r s' := ⟨handler_of_vwalk kit _ q _ _ r _ _ u⟩
theorem Has.sec {s : Mst} {x n P} (u : Has S g h s.lo x n P) : ∃ y s', Sec S g h x s y s' ∧ s'.z = s.z ∧ s.room ≤ s'.room + n ∧ P y := by
  obtain ⟨y, lo', a, b, c, d, e⟩ := u
  refine ⟨y, ⟨s.z, lo', s.mover⟩, ⟨fun _ => acts_of (a.walk _), rfl, fun o => ?_⟩, rfl, ?_, b⟩
  · unfold Mst.armed at *; rwa [c]
  · simp only [Mst.room, d]; split_ifs <;> omega
theorem source_acts (s : Mst) (j : Sit) (v) (u) : acts S g h (.sec (.source j) u) s () ⟨s.z, (sourced S { s.lo.1 with owner := some j } v, s.lo.2), s.mover⟩ :=
  acts_of (Gives.walk (x := .source j) (gives_source _ _ v) _)
def isEnc (x : MoulinHelped.SecretCall Tri) : Bool := x matches .enc _
theorem sec_all (x : MoulinHelped.SecretCall Tri) (u : x.kept = false) (s : Mst) (hr : isEnc x → 0 < s.room) : ∃ y s', secAct S g h x s y s' ∧ s'.z = s.z ∧
    s.room ≤ s'.room + (if isEnc x then 1 else 0) ∧ Nice h (fun _ => True) x y := by
  cases x with
  | hash y => exact (has_hash s.lo y).sec
  | tag n y => exact (has_tag s.lo n y).sec
  | check n y τ => exact (has_check s.lo n y τ).sec
  | run n y => exact (has_run s.lo n y).sec
  | pair i ct n x y => exact (has_pair s.lo i ct n x y).sec
  | ask f => exact (has_ask s.lo f).sec
  | nonce => exact (has_nonce s.lo).sec
  | seed => exact (has_seed s.lo).sec
  | source => exact ⟨(), _, ⟨⟨source_acts s s.mover 0, rfl, fun _ => rfl⟩, rfl⟩, rfl, le_rfl, trivial⟩
  | enc e =>
    by_cases a : s.armed
    · have r := hr rfl
      unfold Mst.room at r
      split_ifs at r with d
      · obtain ⟨y, s', b, c⟩ := (has_enc (S := S) (g := g) (h := h) s.lo e a d (by omega)).sec
        exact ⟨y, s', fun _ => b, c⟩
      · cases r
    · exact ⟨some (List.replicate 1568 0, 0), s, fun b => (a b).elim, rfl, Nat.le_succ _, _, rfl, List.length_replicate⟩
  | hedge y n => exact ⟨(), s, trivial, rfl, le_rfl, trivial⟩
  | outside _ _ _ | commitHash _ _ _ | refused _ _ => exact ⟨[], s, trivial, rfl, le_rfl, trivial⟩
  | onlinePad _ _ _ | draws _ _ | dither _ _ _ | wideMask | disclose _ _ => cases u
variable (S g h) in
def machLow : MoulinHelped.ByteMove.Run.Low Mst g h where
  act := act₀ S g h
  core := (·.z)
  room := Mst.room
  named _ _ := True
  picks := False
  ora _ _ := trivial
  count _ := ⟨rfl, rfl⟩
  look _ := ⟨_, ⟨rfl, rfl⟩, List.length_map _, rfl⟩
  start j _ s _ z d := ⟨⟨z, s.lo, j⟩, ⟨d, rfl, rfl⟩, rfl, rfl, le_rfl⟩
  wave _ _ _ s _ z _ := ⟨⟨z, s.lo, s.mover⟩, trivial, rfl, rfl, le_rfl⟩
  audit _ _ s := ⟨[], s, trivial, rfl, rfl, le_rfl⟩
  owed _ s := ⟨0, s, trivial, rfl, rfl, le_rfl⟩
  sec x u s hr := by
    obtain ⟨y, s', a, b, c, d⟩ := sec_all (S := S) (g := g) (h := h) x u s (by cases x <;> exact hr)
    exact ⟨y, s', a, b, by cases x <;> exact c, le_rfl, d⟩
  fresh e := e.elim
theorem look_acts (s : Mst) : acts S g h .look s (((standOf s.z).s.runs.map (·.log.head?.elim .other (·.1.step))),
    (standOf s.z).s.stored.map fun y => (y.1, y.2.1)) s := ⟨(PMF.mem_support_pure_iff _ _).2 rfl⟩
theorem look_only {s : Mst} {v} (u : acts S g h .look s v s) : v = (((standOf s.z).s.runs.map (·.log.head?.elim .other (·.1.step))),
    (standOf s.z).s.stored.map fun y => (y.1, y.2.1)) := congrArg (·.1) ((PMF.mem_support_pure_iff _ _).1 u.mem)
theorem count_acts (s : Mst) : acts S g h .count s s.z.1.runs.length s := by
  have a : acts S g h .count s (standOf s.z).w.runs.length s := ⟨(PMF.mem_support_pure_iff _ _).2 rfl⟩
  exact (List.length_map _ : (standOf s.z).w.runs.length = s.z.1.runs.length) ▸ a
theorem look_up (s : MoulinHelped.State (three.static ∅)) : ((s.up.runs.map (·.log.head?.elim Step.other (·.1.step))), s.up.stored.map fun y => (y.1, y.2.1)) =
    ((s.runs.map (·.log.head?.elim .other (·.1.step))).map MoulinHelped.Step.up, (s.stored.map fun y => (y.1, y.2.1)).map fun x => (x.1, x.2.up)) := by
  simp only [up_runs, up_stored, List.map_map, comp_def, upOnline, MoulinHelped.Run.up, List.head?_map, Prod.mk.injEq, and_true]
  refine List.map_congr_left fun a _ => ?_
  cases a.log.head? <;> rfl
theorem sec_tied {x : MoulinHelped.SecretCall Tri} {s : Mst} {y s' x' y'} (u') (a : secAct S g h x s y s') (r : SecRel s.mover x y x' y') (e : isEnc x → s.armed) :
    acts S g h (.sec x' u') s y' s' ∧ s'.mover = s.mover ∧ (s.armed ∨ x = .source → s'.armed) := by
  cases r with
  | source => exact ⟨a.1.1 _, a.1.2.1, fun _ => a.2⟩
  | enc => exact ⟨(a (e rfl)).1 _, (a (e rfl)).2.1, fun _ => (a (e rfl)).2.2 (e rfl)⟩
  | _ => exact ⟨a.1 _, a.2.1, fun o => a.2.2 (o.resolve_right nofun)⟩
theorem tied_look (s : Mst) : acts S g h .look s ((s.z.2.runs.map (·.log.head?.elim MoulinHelped.Step.other (·.1.step))).map MoulinHelped.Step.up,
    (s.z.2.stored.map fun y => (y.1, y.2.1)).map fun x => (x.1, x.2.up)) s := (congrArg (acts S g h .look s · s) (look_up s.z.2)).mp (look_acts s)
theorem tied_start {j : Sit} {s s' : Mst} {b} (d : Does g (.start j (.keygen 0)) s.z (.sent b) s'.z) (e : s'.lo = s.lo) :
    acts S g h (.start j (.keygen 0)) s (.sent (MoulinHelped.Message.up (C := ∅) b)) s' := acts_of (by rw [e]; exact bare_start s.lo s.z s'.z d)
theorem tied : Tied (machLow S g h) (acts S g h) (·.mover) := by
  refine ⟨?_, ?_, fun j s b s' a => ⟨tied_start a.1 a.2.1, a.2.2⟩, ⟨Mst.armed, fun x u s y s' x' y' u' a r e => ?_⟩,
    fun l r p s y s' rid wide a k n w => (a k rid).1 n wide w, fun l r p s y s' rid a k n => ?_⟩
  · rintro s _ _ ⟨rfl, rfl⟩; exact count_acts _
  · rintro s _ _ ⟨rfl, rfl⟩; exact ⟨rfl, tied_look _⟩
  · have b := sec_tied u' a r (by cases r <;> exact e)
    exact ⟨b.1, b.2.1, fun o => b.2.2 (o.imp_right fun c => by cases r <;> first | rfl | cases c)⟩
  · obtain ⟨s₁, s₂, x, b, c, e, d⟩ := (a k rid).2 n
    exact ⟨s₁, s₂, x, b, c, fun v u => by rw [look_only u, ← e]; exact look_acts _, d⟩
theorem seed_acts (s : Mst) (hp : s.lo.1.pos = 0) (u) : acts S g h (.sec .seed u) s s.lo.1.names.length ⟨s.z, ({ s.lo.1 with
    pos := s.lo.1.pos + 64, names := s.lo.1.names ++ [s.lo.1.u.read s.lo.1.pos 64], namesOf := s.lo.1.namesOf ++ [s.lo.1.owner] }, s.lo.2), s.mover⟩ := by
  refine acts_of (Gives.walk (x := .seed) ?_ _)
  have a : Gives S g h (Safe.next true s.lo.1 64) s.lo.2 _ (_, s.lo.2) := (next_in s.lo.1 64 (by omega)).symm ▸ Gives.ret _ _ _
  exact a.map _

theorem first_mem (tab : Tab kit) (x : Sit → Dig) : ((fun h => (kit.K.gen (x h)).1, ((({ pk := fun h => (kit.K.gen (x h)).1 } : Wires three), (), Stand.init),
    ({} : Safe three), ({ seeds := x } : Ring three))) : (Party three → Bytes) × St kit) ∈ (fixed tab (raise ((Γ kit).first ()))).support :=
  (PMF.mem_support_bind_iff _ _ _).2 ⟨x, by rw [PMF.support_uniformOfFintype]; trivial, (PMF.mem_support_pure_iff _ _).2 rfl⟩
variable {T : MoulinHelped.Table Tri} {wd : Sit → Vals} (hP : Plain T) (hS : S.Serve T wd) {l : MoulinHelped.Link Tri} {r p e y} {z z' : MoulinHelped.GameState Tri}
theorem late_acts (he : l.runBelow = .inr e) (hf : l.fast = false) (m : Mst) (d : (y, z') ∈ (fixed g ((MoulinHelped.StepCall.next e r p).answer m.z)).support) (rid wide) :
    acts S g h (upStep l r p rid wide) m (MoulinHelped.Response.up (C := ∅) y) ⟨z', m.lo, m.mover⟩ := by
  have e' : Vault.answer false (upStep l r p rid wide) = bare (.next e (MoulinHelped.Broadcast.up (C := ∅) r) (MoulinHelped.Private.up (C := ∅) p)) := by
    simp only [Vault.answer, upLink, he, hf, Sum.elim_inr, Bool.false_eq_true, if_false]
  exact acts_of (e' ▸ bare_late m.lo m.z z' d)
include hP hS in
theorem early_walk (he : l.runBelow = .inl e) (k : l.task = .keygen 0) (h2 : l.n = 2 → l.seeds = []) (hr : l.sid.length = 64) {v}
    (d : (y, z') ∈ (fixed g ((MoulinHelped.StepCall.reply e r { p with named := if l.n = 1 then namedOf T l.party else fun _ => none } 0 v).answer z)).support)
    (lo : (Lows kit).σ) (rid wide) (hv : v = wide.elim 0 fun x => MoulinHelped.wideOf fun c => S.gs (label "draw") (encode [lo.1.names.getD x [], text "wide", le 2 c])) :
    VWalk kit (machTab S g h) (standOf z, lo) (Vault.answer false (upStep l r p rid wide)) (MoulinHelped.Response.up (C := ∅) y) (standOf z', lo) := by
  have k' : (upLink l rid wide).task = .keygen 0 := congrArg (MoulinHelped.Task.up (G := three) (C := ∅)) k
  obtain ⟨nl, a, b⟩ := arc_all (g := g) (h := h) (standOf z) lo k' hP hS hr
  have u := bare_early (S := S) (h := h) lo z z' d
  rw [vault_step (l := upLink l rid wide) _ _ e he h2]
  refine vw_bind a ?_
  rw [b]
  subst hv
  cases wide
  exacts [u, vw_bind (arc_wide _ _ _) u]

theorem machine : Machine := fun g T rid₀ wd hP hw => by
  obtain ⟨S, hS⟩ := streams_exist g T wd hw
  refine ⟨Mst, machTab S g (machH rid₀), machH rid₀, machLow S g _, acts S g _, (·.mover), Mst.low, mach_fair S g _, rfl, mach_hash_rid rid₀, tied,
    fun _ _ _ _ a => a.mem, fun _ => rfl, ⟨triPk, ⟨.init, ({}, { seeds := triSeed }), ⟨0, by decide⟩⟩, first_mem _ triSeed, tri_keys, rfl,
      show 6 ≤ 128 - 0 by decide⟩, fun l r p m e y z he k hn h2 hr d => ?_, fun l r p m e y z he hf d => ?_⟩
  · by_cases n : l.n = 23
    · obtain ⟨v, hv⟩ := hS.2.2 l.party
      rw [if_pos (show l.n = 23 ∧ _ from ⟨n, by rw [k]⟩)] at d
      have a := source_acts (S := S) (g := g) (h := machH rid₀) m l.party v rfl
      have b := seed_acts (S := S) (g := g) (h := machH rid₀) ⟨m.z, (sourced S { m.lo.1 with owner := some l.party } v, m.lo.2), m.mover⟩ rfl rfl
      refine ⟨⟨z, (_, m.lo.2), m.mover⟩, fun _ rid => ⟨fun c => (c n).elim, fun _ => ⟨_, _, _, a, b, rfl,
        acts_of (early_walk hP hS he k h2 hr d _ rid _ ?_)⟩⟩, rfl, le_rfl, le_rfl⟩
      simp only [Option.elim_some, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
      exact (hv m.lo.1.hedge.1 (le 8 m.lo.1.hedge.2)).symm
    · rw [if_neg (show ¬ (l.n = 23 ∧ _) from fun c => n c.1)] at d
      refine ⟨⟨z, m.lo, m.mover⟩, fun _ rid => ⟨fun _ wide w => ?_, fun c => (n c).elim⟩, rfl, le_rfl, le_rfl⟩
      obtain rfl := w (by omega)
      exact acts_of (early_walk hP hS he k h2 hr d _ rid _ rfl)
  · by_cases n : l.n = 23
    · have a := source_acts (S := S) (g := g) (h := machH rid₀) m l.party 0 rfl
      have b := seed_acts (S := S) (g := g) (h := machH rid₀) ⟨m.z, (sourced S { m.lo.1 with owner := some l.party } 0, m.lo.2), m.mover⟩ rfl rfl
      exact ⟨⟨z, (_, m.lo.2), m.mover⟩, fun _ rid => ⟨fun c => (c n).elim, fun _ => ⟨_, _, _, a, b, rfl, late_acts he hf ⟨m.z, (_, m.lo.2), m.mover⟩ d rid _⟩⟩, rfl, le_rfl, le_rfl⟩
    · exact ⟨⟨z, m.lo, m.mover⟩, fun _ rid => ⟨fun _ wide _ => late_acts he hf m d rid wide, fun c => (n c).elim⟩, rfl, le_rfl, le_rfl⟩
end MoulinHelped.Adaptive.OnBytes.Witness.Run
