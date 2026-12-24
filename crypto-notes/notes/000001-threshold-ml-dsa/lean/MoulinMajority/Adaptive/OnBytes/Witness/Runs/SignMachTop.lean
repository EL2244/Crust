import MoulinMajority.Adaptive.OnBytes.Witness.Runs.SignMachCore
import MoulinMajority.Adaptive.OnBytes.Witness.Runs.SignMachArc
import MoulinMajority.Adaptive.OnBytes.Witness.Run.MachTop
import MoulinMajority.Witness.SigningOnBytes.MachTop
/-! # The lower part of the game with falls as a machine for a key generation, a batch and a session -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs.Sign
open Classical Finset Function Shared.Games Common Moulin.Proof
open MoulinMajority.Adaptive.Witness (three three_members spent Blind)
open MoulinMajority.ByteMove.Run (Tri Sit Streams Plain side namedOf drawnOf Nice)
open MoulinMajority.Adaptive.OnBytes.Witness.Run
open Moulin.Proof.Box (Ora X)
open MoulinMajority.ByteMove.Run (triSeed triPk tri_keys)
open MoulinMajority.ByteMove.Run.Sign (mark Low2 Marked Batch)
open MoulinMajority.ByteMove.Run.Sign.Mach (pickT streams2 gs2 serve_wide prf2_run all_partners getD_head)
open MoulinMajority.Approvals (Does)
variable (S : Streams) (g : MoulinMajority.Oracles) (h : Bytes → Dig)

def IsKey {G : Setup} (l : MoulinMajority.Link (S0 G)) : Prop := (l.task matches .keygen _) = true
structure St2 where (z : MoulinMajority.GameState Tri) (op : Opened) (lo : (Lows kit).σ) (mover : Sit)
def St2.low (s : St2) : Run.Below := (((), stand s.z s.op), s.lo)
def St2.armed (s : St2) : Prop := s.lo.1.owner.isSome
def St2.room (s : St2) : ℕ := if s.lo.2.down = [] then 128 - s.lo.2.made.length else 0
abbrev St2.names (s : St2) : List Bytes := s.lo.1.names
structure does (q : Vault three) (s : St2) (r : q.Reply) (s' : St2) : Prop where
  mem : (r, s'.low) ∈ (fixed (machTab S g h) (raise (handler kit q s.low))).support
def Sec2 (x : SecretCall three) (s : St2) (y : x.Reply) (s' : St2) : Prop :=
  (∀ u, does S g h (.sec x u) s y s') ∧ s'.mover = s.mover ∧ (s.armed → s'.armed)
def secAct2 : (x : MoulinMajority.SecretCall Tri) → St2 → x.Reply → St2 → Prop
  | .ask f, s, y, s' => Sec2 S g h (.ask f) s y s' | .hash x, s, y, s' => Sec2 S g h (.hash x) s y s'
  | .source, s, _, s' => Sec2 S g h (.source s.mover) s () s' ∧ s'.armed | .nonce, s, y, s' => Sec2 S g h .nonce s y s'
  | .seed, s, y, s' => Sec2 S g h .seed s y s' | .enc x, s, y, s' => s.armed → Sec2 S g h (.enc x) s y s'
  | .pair i ct n a b, s, y, s' => Sec2 S g h (.pair i ct n a b) s y s'
  | .run n a, s, y, s' => Sec2 S g h (.run n a) s y s' ∧ s'.names.getD y [] = mark a
  | .tag n a, s, y, s' => Sec2 S g h (.tag n a) s y s' | .check n a τ, s, y, s' => Sec2 S g h (.check n a τ) s y s'
  | .commitHash n b a, s, y, s' => Sec2 S g h (.commitHash n b a) s y s'
  | _, _, _, _ => True
abbrev upStep2 (l : MoulinMajority.Link Tri) (r : MoulinMajority.Broadcast Tri) (p : MoulinMajority.Private Tri) (rid : Option (SessionId three)) (wide : Option ℕ) : Vault three :=
  .step (Runs.upLink (G := three) l rid wide) (Runs.upB (G := three) r) (Runs.upP (G := three) p)
def act₁ : (x : MoulinMajority.Vault Tri) → St2 → x.Reply → St2 → Prop
  | .ora x, s, y, s' => y = g x ∧ s' = s
  | .count, s, y, s' => y = s.z.1.runs.length ∧ s' = s
  | .look, s, y, s' => y = (s.z.2.runs.map (·.log.head?.elim .other (·.1.step)), s.z.2.stored.map fun y => (y.1, y.2.1)) ∧ s' = s
  | .start j t, s, y, s' => Does g (.start j t) s.z y s'.z ∧ s'.lo = s.lo ∧ s'.op = s.op ∧ s'.mover = j
  | .sign e ts m, s, y, s' => ∀ b, y = .sent b → does S g h (.sign e ts m) s (.sent (Runs.upM (G := three) b)) s'
  | .audit l b, s, y, s' => ∀ rid wide, does S g h (.audit (Runs.upLink (G := three) l rid wide) (Runs.upM (G := three) b)) s y s'
  | .step l r p, s, y, s' => ∀ rid, (¬ (l.n = 23 ∧ IsKey (G := three) l) → ∀ wide, WideOk (G := three) l wide →
      does S g h (upStep2 l r p rid wide) s (Runs.upR (G := three) y) s') ∧
    (l.n = 23 → IsKey (G := three) l → ∃ s₁ s₂ x, does S g h (.sec (.source l.party)) s () s₁ ∧ does S g h (.sec .seed) s₁ x s₂ ∧ s₂.z = s.z ∧
      does S g h (upStep2 l r p rid (some x)) s₂ (Runs.upR (G := three) y) s')
  | .sec x _, s, y, s' => secAct2 S g h x s y s'
  | _, _, _, _ => True
def act₂ (x : MoulinMajority.Vault Tri) (s : St2) (y : x.Reply) (s' : St2) : Prop := act₁ S g h x s y s' ∧ s.names <+: s'.names
variable {S g h}
theorem does_of {q : Vault three} {s s' : St2} {r} (u : VWalk kit (machTab S g h) (stand s.z s.op, s.lo) (Vault.answer false q) r (stand s'.z s'.op, s'.lo)) :
    does S g h q s r s' := ⟨handler_of_vwalk kit _ q _ _ r _ _ u⟩
theorem sec_of {s : St2} {x : SecretCall three} {y lo'} (a : Run.Gives S g h (s.lo.1.answer kit true x) s.lo.2 y lo') (c : lo'.1.owner = s.lo.1.owner) :
    Sec2 S g h x s y ⟨s.z, s.op, lo', s.mover⟩ := ⟨fun _ => does_of (a.walk _), rfl, fun o => by unfold St2.armed at *; rwa [c]⟩
theorem next_names (s : Safe three) (ρ : Ring three) (n : ℕ) :
    ∃ y s', Run.Gives S g h (s.next true n) ρ y (s', ρ) ∧ y.length = n ∧ s'.owner = s.owner ∧ s'.names = s.names := by
  by_cases hp : 2 ^ 25 < s.pos + n
  · refine ⟨(sourced S s 0).u.read 0 n, { sourced S s 0 with pos := 0 + n }, ?_, by simp [Stream.read], rfl, rfl⟩
    simp only [Safe.next, Safe.room, if_true]
    rw [if_pos hp]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, by simp, (PMF.mem_support_pure_iff _ _).2 rfl⟩
  · rw [next_in s n (by omega)]
    exact ⟨_, _, Run.Gives.ret _ _ _, by simp [Stream.read], rfl, rfl⟩
theorem source_does (s : St2) (j : Sit) (v) (u) :
    does S g h (.sec (.source j) u) s () ⟨s.z, s.op, (sourced S { s.lo.1 with owner := some j } v, s.lo.2), s.mover⟩ :=
  does_of (Run.Gives.walk (x := .source j) (gives_source _ _ v) _)
theorem room_same {s : St2} {lo' : Safe three} {m} : s.room ≤ St2.room ⟨s.z, s.op, (lo', s.lo.2), m⟩ + 0 := le_rfl
theorem enc_all (e : Sit ⊕ Bytes) (s : St2) (a : s.armed) (hr : 0 < s.room) : ∃ y s', Sec2 S g h (.enc e) s y s' ∧ s'.z = s.z ∧ s.room ≤ s'.room + 1 ∧
    s'.names = s.names ∧ ∃ x ∈ y, x.1.length = 1568 := by
  have len (pk c) : (kit.K.enc pk c).1.length = 1568 := by
    show (List.ofFn c ++ List.replicate 1536 0).length = 1568
    simp only [List.length_append, List.length_ofFn, List.length_replicate]
  unfold St2.room at hr
  split_ifs at hr with hd
  swap; · cases hr
  obtain ⟨c, s', b, -, b', b''⟩ := next_names (S := S) (g := g) (h := h) s.lo.1 s.lo.2 32
  rcases e with i | key
  · obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 a
    have may : s.lo.2.May kit o i := ⟨mem_univ _, rfl, hd ▸ List.not_mem_nil, hd ▸ List.not_mem_nil, List.countP_le_length.trans_lt (show _ < 128 by omega)⟩
    let y := kit.K.enc (kit.K.gen (s.lo.2.seeds i)).1 (c.getD · 0)
    refine ⟨some (y.1, s'.kems.length), _, sec_of (lo' := ({ s' with kems := s'.kems ++ [.inl s.lo.2.made.length] },
      { s.lo.2 with made := s.lo.2.made ++ [⟨o, i, y.1, List.ofFn y.2, List.ofFn fun n : Fin 32 => c.getD n 0⟩] })) ?_ b', rfl, ?_, b'',
      _, rfl, len (kit.K.gen (s.lo.2.seeds i)).1 _⟩
    · simp only [Safe.answer, e, Option.elim_some, if_true]
      refine b.bind ?_
      show _ ∈ (fixed _ (raise (right (lower (Ring.step kit false s.lo.2 _ _ _ (.enc o i _))) >>= _))).support
      simp only [Ring.step, if_pos may]
      exact (PMF.mem_support_pure_iff _ _).2 rfl
    · simp only [St2.room, hd, if_true, List.length_append, List.length_singleton]; omega
  · exact ⟨_, _, sec_of (x := .enc (.inr key)) (b.map _) b', rfl, Nat.le_succ _, b'', _, rfl, len key _⟩
theorem gives_pair (lo : (Lows kit).σ) (i : Party three) (ct n x y) : Run.Gives S g h (lo.1.answer kit true (.pair i ct n x y)) lo.2 lo.1.pairs.length
    ({ lo.1 with pairs := lo.1.pairs ++ [xor64 0 0], pairsOf := lo.1.pairsOf ++ [some i] }, { lo.2 with tried := lo.2.tried ++ [(i, ct)] }) := by
  have e : lo.2.made.findIdx? (fun c => decide (false = true ∧ c.host = i ∧ c.ct = ct)) = none := by simp
  unfold Run.Gives
  simp only [Safe.answer]
  cases lo.1.kems.getD n (.inr []) <;>
  · show _ ∈ (fixed _ (raise (right (lower (Ring.step kit false lo.2 _ _ _ (.theirs i ct (encode y)))) >>= _))).support
    simp only [Ring.step, e]
    exact (PMF.mem_support_pure_iff _ _).2 rfl
variable (hrun : ∀ ys, (S.prf (label "run") (encode ys)).read 0 64 = mark ys)
include hrun in
theorem sec_all2 (x : MoulinMajority.SecretCall Tri) (u : x.kept = false) (s : St2) (hr : isEnc x → 0 < s.room) : ∃ y s', (secAct2 S g h x s y s' ∧ s.names <+: s'.names) ∧
    s'.z = s.z ∧ s.room ≤ s'.room + (if isEnc x then 1 else 0) ∧ Nice h (· < s'.names.length) x y := by
  have same {x' : SecretCall three} {y} (a : Run.Gives S g h (s.lo.1.answer kit true x') s.lo.2 y s.lo) : Sec2 S g h x' s y s := sec_of a rfl
  cases x with
  | hash y => exact ⟨_, s, ⟨same ((PMF.mem_support_pure_iff _ _).2 rfl), List.prefix_refl _⟩, rfl, le_rfl, rfl⟩
  | tag n y => exact ⟨(S.prf (label "echo") (encode y)).read 0 32, s, ⟨same ((PMF.mem_support_pure_iff _ _).2 rfl), List.prefix_refl _⟩, rfl, le_rfl, by
      show _ = _; rw [S.echo]; simp [Stream.read, MoulinMajority.ByteMove.Run.zeros, Moulin.Engine.nth, List.map_const']⟩
  | check n y τ => exact ⟨decide (τ = (S.prf (label "echo") (encode y)).read 0 32), s, ⟨same ((PMF.mem_support_pure_iff _ _).2 rfl), List.prefix_refl _⟩,
      rfl, le_rfl, fun e => by rw [S.echo, e]; simp [Stream.read, MoulinMajority.ByteMove.Run.zeros, Moulin.Engine.nth, List.map_const']⟩
  | commitHash n b y => exact ⟨_, s, ⟨same ((PMF.mem_support_pure_iff _ _).2 rfl), List.prefix_refl _⟩, rfl, le_rfl, trivial⟩
  | run n y =>
    refine ⟨s.names.length, _, ⟨⟨sec_of (x := .run n y) (lo' := ({ s.lo.1 with
      names := s.names ++ [(S.prf (label "run") (encode y)).read 0 64], namesOf := s.lo.1.namesOf ++ [s.lo.1.pairsOf.getD n none] }, s.lo.2))
      ((PMF.mem_support_pure_iff _ _).2 rfl) rfl, ?_⟩, List.prefix_append _ _⟩, rfl, le_rfl, by simp [Nice, St2.names]⟩
    simp only [St2.names, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero, hrun]
  | pair i ct n x y => exact ⟨_, _, ⟨sec_of (x := .pair i ct n x y) (gives_pair s.lo i ct n x y) rfl, List.prefix_refl _⟩, rfl, le_rfl, trivial⟩
  | ask f =>
    cases f with
    | hash y => exact ⟨_, s, ⟨same ((PMF.mem_support_pure_iff _ _).2 rfl), List.prefix_refl _⟩, rfl, le_rfl, trivial⟩
    | prf key w y =>
      by_cases c : w = label "pair"
      · refine ⟨(0 : Stream), s, ⟨same ?_, List.prefix_refl _⟩, rfl, le_rfl, trivial⟩
        simp only [Safe.answer, Safe.ask, if_pos c]; exact (PMF.mem_support_pure_iff _ _).2 rfl
      · refine ⟨S.prf w y, s, ⟨same ?_, List.prefix_refl _⟩, rfl, le_rfl, trivial⟩
        simp only [Safe.answer, Safe.ask, if_neg c]; exact (PMF.mem_support_pure_iff _ _).2 rfl
    | g w y =>
      cases e : s.lo.1.opened.find? fun x => w = label "source" ∧ encode [x.1] <+: y with
      | none =>
        refine ⟨S.gs w y, s, ⟨same ?_, List.prefix_refl _⟩, rfl, le_rfl, fun e => e ▸ S.audit y⟩
        simp only [Safe.answer, Safe.ask, e]; exact (PMF.mem_support_pure_iff _ _).2 rfl
      | some x =>
        refine ⟨if y.drop (encode [x.1]).length = x.2.2.1 then headed 0 x.2.2.2 else 0, s, ⟨same ?_, List.prefix_refl _⟩, rfl, le_rfl, fun a => ?_⟩
        · simp only [Safe.answer, Safe.ask, e]; exact (PMF.mem_support_pure_iff _ _).2 rfl
        · have u := List.find?_some e
          have := (of_decide_eq_true u).1
          rw [a] at this
          exact absurd this (by decide +kernel)
  | nonce =>
    obtain ⟨y, s', a, b, c, d⟩ := next_names (S := S) (g := g) (h := h) s.lo.1 s.lo.2 64
    exact ⟨y, _, ⟨sec_of (x := .nonce) a c, by show s.lo.1.names <+: s'.names; rw [d]⟩, rfl, le_rfl, b⟩
  | seed =>
    obtain ⟨y, s', a, b, c, d⟩ := next_names (S := S) (g := g) (h := h) s.lo.1 s.lo.2 64
    exact ⟨_, _, ⟨sec_of (x := .seed) (a.map _) c, by show s.lo.1.names <+: s'.names ++ _; rw [d]; exact List.prefix_append _ _⟩, rfl, le_rfl, by simp [Nice, St2.names]⟩
  | source => exact ⟨(), _, ⟨⟨⟨source_does s s.mover 0, rfl, fun _ => rfl⟩, rfl⟩, List.prefix_refl _⟩, rfl, le_rfl, trivial⟩
  | enc e =>
    by_cases a : s.armed
    · obtain ⟨y, s', b, c, d, e', f⟩ := enc_all (S := S) (g := g) (h := h) e s a (hr rfl)
      exact ⟨y, s', ⟨fun _ => b, e' ▸ List.prefix_refl _⟩, c, d, f⟩
    · exact ⟨some (List.replicate 1568 0, 0), s, ⟨fun b => (a b).elim, List.prefix_refl _⟩, rfl, Nat.le_succ _, _, rfl, List.length_replicate⟩
  | hedge y n => exact ⟨(), s, ⟨trivial, List.prefix_refl _⟩, rfl, le_rfl, trivial⟩
  | outside _ _ _ | refused _ _ => exact ⟨[], s, ⟨trivial, List.prefix_refl _⟩, rfl, le_rfl, trivial⟩
  | onlinePad _ _ _ | draws _ _ | dither _ _ _ | wideMask | disclose _ _ => cases u
theorem named_le {s s' : St2} (p : s.names <+: s'.names) : (fun i => i < s.names.length) ≤ fun i => i < s'.names.length := fun _ a => a.trans_le p.length_le
def machLow2 : Low2 St2 g h where
  act := act₂ S g h
  core := (·.z)
  room := St2.room
  named s i := i < s.names.length
  picks := False
  ora _ _ := ⟨⟨rfl, rfl⟩, List.prefix_refl _⟩
  count _ := ⟨⟨rfl, rfl⟩, List.prefix_refl _⟩
  look _ := ⟨_, ⟨⟨rfl, rfl⟩, List.prefix_refl _⟩, List.length_map _, rfl⟩
  start j _ s _ z d := ⟨⟨z, s.op, s.lo, j⟩, ⟨⟨d, rfl, rfl, rfl⟩, List.prefix_refl _⟩, rfl, rfl, le_rfl⟩
  wave e ts m s y z d := by
    cases y with
    | sent b =>
      obtain ⟨op', w⟩ := sign_at (S := S) (h := h) s.lo s.z z s.op d
      exact ⟨⟨z, op', s.lo, s.mover⟩, ⟨fun _ c => by cases c; exact does_of w, List.prefix_refl _⟩, rfl, rfl, le_rfl⟩
    | _ => exact ⟨⟨z, s.op, s.lo, s.mover⟩, ⟨nofun, List.prefix_refl _⟩, rfl, rfl, le_rfl⟩
  audit l b s := ⟨((l.audited.sort (· ≤ ·)).map fun c => s.lo.1.names.getD (l.seeds.getD c 0) []).flatten, s, ⟨fun rid wide => does_of
    (arc_audit (g := g) (h := h) (stand s.z s.op) s.lo (S := S) (Runs.upLink (G := three) l rid wide) (Runs.upM (G := three) b)), List.prefix_refl _⟩, rfl, rfl, le_rfl⟩
  sec x u s hr := by
    obtain ⟨y, s', a, b, c, d⟩ := sec_all2 (g := g) (h := h) hrun x u s (by cases x <;> exact hr)
    exact ⟨y, s', a, b, by cases x <;> exact c, named_le a.2, d⟩
  fresh e := e.elim
  name s i := s.names.getD i []
  run _ _ _ _ _ _ a := a.1.2
  keep _ s _ s' a i n := ⟨named_le a.2 i n, by obtain ⟨t, e⟩ := a.2; rw [← e, List.getD_append _ _ _ _ n]⟩
  seen _ := ⟨⟨rfl, rfl⟩, List.prefix_refl _⟩
  fn _ s := ⟨sec_of (s := s) (x := .ask (.hash _)) (lo' := s.lo) ((PMF.mem_support_pure_iff _ _).2 rfl) rfl, List.prefix_refl _⟩
theorem look_does (s : St2) : does S g h .look s (((stand s.z s.op).s.runs.map (·.log.head?.elim .other (·.1.step))),
    (stand s.z s.op).s.stored.map fun y => (y.1, y.2.1)) s := ⟨(PMF.mem_support_pure_iff _ _).2 rfl⟩
theorem look_one {s : St2} {v} (u : does S g h .look s v s) : v = (((stand s.z s.op).s.runs.map (·.log.head?.elim .other (·.1.step))),
    (stand s.z s.op).s.stored.map fun y => (y.1, y.2.1)) := congrArg (·.1) ((PMF.mem_support_pure_iff _ _).1 u.mem)
theorem count_does (s : St2) : does S g h .count s s.z.1.runs.length s := by
  have a : does S g h .count s (stand s.z s.op).w.runs.length s := ⟨(PMF.mem_support_pure_iff _ _).2 rfl⟩
  exact (List.length_map _ : (stand s.z s.op).w.runs.length = s.z.1.runs.length) ▸ a
theorem sec_tied2 {x : MoulinMajority.SecretCall (S0 three)} {s : St2} {y s' x' y'} (u') (a : secAct2 S g h x s y s') (r : Runs.SecRel (G := three) s.mover x y x' y')
    (e : isEnc x → s.armed) : does S g h (.sec x' u') s y' s' ∧ s'.mover = s.mover ∧ (s.armed ∨ x = .source → s'.armed) := by
  cases r with
  | source => exact ⟨a.1.1 _, a.1.2.1, fun _ => a.2⟩
  | enc => exact ⟨(a (e rfl)).1 _, (a (e rfl)).2.1, fun _ => (a (e rfl)).2.2 (e rfl)⟩
  | run => exact ⟨a.1.1 _, a.1.2.1, fun o => a.1.2.2 (o.resolve_right nofun)⟩
  | _ => exact ⟨a.1 _, a.2.1, fun o => a.2.2 (o.resolve_right nofun)⟩
theorem tied2 : Runs.Tied (G := three) (act₂ S g h) (does S g h) (·.mover) (fun _ => 0) fun _ _ => True := by
  refine ⟨?_, ?_, ?_, fun j t s b s' a => ⟨does_of ?_, a.1.2.2.2, rfl⟩, fun e ts m s b s' a => a.1 b rfl, fun l b s y s' rid wide a => a.1 rid wide,
    ⟨St2.armed, fun _ => True, fun x u s y s' x' y' u' a r e => ?_, fun _ _ _ _ _ _ => trivial⟩,
    fun l r p s y s' rid wide a n w => (a.1 rid).1 n wide w, fun l r p s y s' rid a n k => ?_⟩
  · rintro z s _ _ ⟨⟨rfl, rfl⟩, -⟩; exact ⟨rfl, ⟨(PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
  · rintro s _ _ ⟨⟨rfl, rfl⟩, -⟩; exact ⟨rfl, count_does _⟩
  · rintro s _ _ ⟨⟨rfl, rfl⟩, -⟩; exact ⟨rfl, (congrArg (does S g h .look _ · _) (look_up _)).mp (look_does _)⟩
  · rw [a.1.2.1, a.1.2.2.1]; exact start_at s.lo s.z s'.z s.op a.1.1
  · have b := sec_tied2 u' a.1 r (by cases r <;> exact e)
    exact ⟨b.1, b.2.1, rfl, fun o => b.2.2 (o.imp_right fun c => by cases r <;> first | rfl | cases c), fun _ => trivial⟩
  · obtain ⟨s₁, s₂, x, b, c, e, d⟩ := (a.1 rid).2 n k
    refine ⟨s₁, s₂, x, b, c, fun v u => ?_, d⟩
    rw [look_one u, ← e]; exact look_does s₂
theorem seed_does (s : St2) (hp : s.lo.1.pos = 0) (u) : does S g h (.sec .seed u) s s.lo.1.names.length ⟨s.z, s.op, ({ s.lo.1 with
    pos := s.lo.1.pos + 64, names := s.lo.1.names ++ [s.lo.1.u.read s.lo.1.pos 64], namesOf := s.lo.1.namesOf ++ [s.lo.1.owner] }, s.lo.2), s.mover⟩ := by
  refine does_of (Run.Gives.walk (x := .seed) ?_ _)
  have a : Run.Gives S g h (Safe.next true s.lo.1 64) s.lo.2 _ (_, s.lo.2) := (next_in s.lo.1 64 (by omega)).symm ▸ Run.Gives.ret _ _ _
  exact a.map _
variable {l : MoulinMajority.Link Tri} {r p e y} {z z' : MoulinMajority.GameState Tri}
theorem late_does (he : l.runBelow = .inr e) (m : St2) (d : (y, z') ∈ (fixed g ((MoulinMajority.StepCall.next e r p).answer m.z)).support) (rid wide) :
    does S g h (upStep2 l r p rid wide) m (Runs.upR (G := three) y) ⟨z', m.op, m.lo, m.mover⟩ := by
  have e' : Vault.answer false (upStep2 l r p rid wide) = bare (.next e (Runs.upB (G := three) r) (Runs.upP (G := three) p)) := by
    simp only [Vault.answer, Runs.upLink, he, Sum.elim_inr]
  exact does_of (e' ▸ late_at m.lo m.z z' m.op d)
/-- The streams of a first reply, for a task whose table the session identifier picks. -/
theorem arcs {T₁ T₂ b₂ v T} (hrun) (k : MoulinMajority.ByteMove.Run.Script.Kind l.task) (hT : pickT T₁ T₂ b₂ (l.sid.getD 0 0) = T) (hP : Plain T) (hr : l.sid.length = 64) (m : St2)
    (mk : l.n = 1 → Marked (machLow2 (S := streams2 T₁ T₂ b₂ v) (g := g) (h := h) hrun) m l) (y : Stand three) (rid wide) :
    ∃ nl, VWalk kit (machTab (streams2 T₁ T₂ b₂ v) g h) (y, m.lo) (stepArcs (Runs.upLink (G := three) l rid wide)) nl (y, m.lo) ∧
      (fun i => nl.lookup i) = fun i => ((if l.n = 1 then namedOf T l.party else fun _ => none) i).map upPair := by
  by_cases n : l.n = 1
  · subst hT
    rw [if_pos n]
    refine arc_all2 (l := Runs.upLink (G := three) l rid wide) y m.lo hP ?_ hr ?_ n fun o ho => ⟨?_, _, (mk n o (all_partners k o ho)).2⟩
    · exact (up_receivers _).trans k.new
    · exact (up_parties _).trans k.old
    · have := all_partners k o ho
      obtain ⟨⟩ := l
      rcases k with k | ⟨key, -, k⟩ <;> cases k <;> exact this
  · exact ⟨[], arc_none _ _ _ n, by rw [if_neg n]; rfl⟩

theorem early_named (lo : (Lows kit).σ) (z₀ : MoulinMajority.GameState Tri) (op) {N N' v v' d d'} (hN : N' = fun i => (N i).map upPair) (hv : v' = v) (hd : d' = d)
    (u : (y, z) ∈ (fixed g ((MoulinMajority.StepCall.reply e r { p with named := N } d v).answer z₀)).support) :
    VWalk kit (machTab S g h) (stand z₀ op, lo) (bare (.reply e (Runs.upB (G := three) r) { Runs.upP (G := three) p with named := N' } d' v'))
      (Runs.upR (G := three) y) (stand z op, lo) := by
  subst hN hv hd
  have e : ({ Runs.upP (G := three) p with named := fun i => (N i).map upPair } : Private three) = Runs.upP (G := three) { p with named := N } := rfl
  rw [e]
  exact early_at (S := S) (g := g) (h := h) (r := r) (p := { p with named := N }) (y := y) lo z₀ z op u
/-- The safe after the call of the source and the seed of the wide masks. -/
def seeded (S : Streams) (s : Safe three) (j : Party three) (c : Fin 64 → Fin 256) : Safe three := { sourced S { s with owner := some j } c with
  pos := 0 + 64, names := s.names ++ [(sourced S { s with owner := some j } c).u.read 0 64], namesOf := s.namesOf ++ [some j] }
theorem seeded_does (m : St2) (j : Sit) (c) : ∃ s₁, does S g h (.sec (.source j)) m () s₁ ∧
    does S g h (.sec .seed) s₁ m.names.length ⟨m.z, m.op, (seeded S m.lo.1 j c, m.lo.2), m.mover⟩ :=
  ⟨_, source_does m j c rfl, seed_does ⟨m.z, m.op, (sourced S { m.lo.1 with owner := some j } c, m.lo.2), m.mover⟩ rfl rfl⟩
theorem seeded_pre (m : St2) (j : Sit) (c z) : m.names <+: St2.names ⟨z, m.op, (seeded S m.lo.1 j c, m.lo.2), m.mover⟩ := List.prefix_append _ _
theorem next_ok (he : l.runBelow = .inr e) (m : St2) (d : (y, z) ∈ (fixed g ((MoulinMajority.StepCall.next e r p).answer m.z)).support) :
    ∃ m', act₂ S g h (.step l r p) m y m' ∧ m'.z = z ∧ m.room ≤ m'.room + 0 ∧ (fun i => i < m.names.length) ≤ fun i => i < m'.names.length := by
  by_cases n : l.n = 23 ∧ IsKey (G := three) l
  · obtain ⟨s₁, a, b⟩ := seeded_does (S := S) (g := g) (h := h) m l.party 0
    exact ⟨⟨z, m.op, (seeded S m.lo.1 l.party 0, m.lo.2), m.mover⟩, ⟨fun rid => ⟨fun c => (c n).elim, fun _ _ => ⟨_, _, _, a, b, rfl,
      late_does he ⟨m.z, m.op, (seeded S m.lo.1 l.party 0, m.lo.2), m.mover⟩ d rid _⟩⟩, seeded_pre ..⟩, rfl, le_rfl, named_le (seeded_pre ..)⟩
  · exact ⟨⟨z, m.op, m.lo, m.mover⟩, ⟨fun rid => ⟨fun _ wide _ => late_does he m d rid wide, fun a b => (n ⟨a, b⟩).elim⟩, List.prefix_refl _⟩, rfl, le_rfl, le_rfl⟩
theorem wide_ok (he : l.runBelow = .inl e) (k : l.task = .keygen 0) (n : l.n = 23) (m : St2) {c : Fin 64 → Fin 256} {x}
    (hc : ∀ a b : Bytes, (MoulinMajority.wideOf fun x => S.gs (label "draw") (encode [(S.gs (label "source") (encode [List.ofFn c, a, b])).read 0 64, text "wide", le 2 x])) = x)
    (d : (y, z) ∈ (fixed g ((MoulinMajority.StepCall.reply e r { p with named := fun _ => none } 0 x).answer m.z)).support) :
    ∃ m', act₂ S g h (.step l r p) m y m' ∧ m'.z = z ∧ m.room ≤ m'.room + 0 ∧ (fun i => i < m.names.length) ≤ fun i => i < m'.names.length := by
  obtain ⟨s₁, a, b⟩ := seeded_does (S := S) (g := g) (h := h) m l.party c
  refine ⟨⟨z, m.op, (seeded S m.lo.1 l.party c, m.lo.2), m.mover⟩, ⟨fun rid => ⟨fun c => (c ⟨n, by unfold IsKey; rw [k]⟩).elim, fun _ _ =>
    ⟨_, _, _, a, b, rfl, does_of ?_⟩⟩, seeded_pre ..⟩, rfl, le_rfl, named_le (seeded_pre ..)⟩
  rw [vault_step (l := Runs.upLink (G := three) l rid _) _ _ e he fun c => absurd (n.symm.trans c) (by decide)]
  refine vw_bind (arc_none _ _ _ (show l.n ≠ 1 by omega)) (vw_bind (arc_wide _ _ _) ?_)
  refine early_named (seeded S m.lo.1 l.party c, m.lo.2) m.z m.op rfl ?_ rfl d
  rw [← hc m.lo.1.hedge.1 (le 8 m.lo.1.hedge.2), show (seeded S m.lo.1 l.party c).names.getD m.names.length [] =
    (S.gs (label "source") (encode [List.ofFn c, m.lo.1.hedge.1, le 8 m.lo.1.hedge.2])).read 0 64 from List.getD_append_right _ _ _ _ le_rfl |>.trans (by
      rw [Nat.sub_self]; rfl)]
theorem plain_ok (he : l.runBelow = .inl e) (h2 : l.n = 2 → l.seeds = []) (m : St2) {N rid}
    (d : (y, z) ∈ (fixed g ((MoulinMajority.StepCall.reply e r { p with named := N } 0 0).answer m.z)).support)
    (a : ∃ nl, VWalk kit (machTab S g h) (stand m.z m.op, m.lo) (stepArcs (Runs.upLink (G := three) l rid none)) nl (stand m.z m.op, m.lo) ∧
      (fun i => nl.lookup i) = fun i => (N i).map upPair) : does S g h (upStep2 l r p rid none) m (Runs.upR (G := three) y) ⟨z, m.op, m.lo, m.mover⟩ := by
  obtain ⟨nl, a, b⟩ := a
  refine does_of ?_
  rw [vault_step (l := Runs.upLink (G := three) l rid none) _ _ e he h2]
  exact vw_bind a (early_named m.lo m.z m.op b rfl rfl d)
theorem two_ok {T₁ T₂ b₂ v} (he : l.runBelow = .inl e) (n : l.n = 2) (row : l.task.roundingRow = Tri.roundingRow 0) (m : St2) {rid}
    (d : (y, z) ∈ (fixed g ((MoulinMajority.StepCall.reply e r { p with named := fun _ => none } 0 0).answer m.z)).support) :
    does (streams2 T₁ T₂ b₂ v) g h (upStep2 l r p rid none) m (Runs.upR (G := three) y) ⟨z, m.op, m.lo, m.mover⟩ := by
  refine does_of ?_
  rw [vault_two (l := Runs.upLink (G := three) l rid none) _ _ e he n rfl]
  refine vw_bind (arc_none _ _ _ (show l.n ≠ 1 by omega)) ?_
  rw [show (Runs.upLink (G := three) l rid none).task.roundingRow = Tri.roundingRow 0 from (up_roundingRow _).trans row]
  refine vw_bind (arc_mapM _ _ _ _ (fun _ => (0 : Pair)) _ fun x _ => dith_point _ _ _ _) ?_
  have e0 : (fun c => (((Runs.upLink (G := three) l rid none).seeds.zipIdx.map fun _ => (0 : Pair)).getD c 0)) = 0 := by
    funext c; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases (Runs.upLink (G := three) l rid none).seeds.zipIdx[c]? <;> rfl
  exact early_named m.lo m.z m.op rfl rfl e0 d

theorem machine : Machine := fun g T₁ T₂ rid₁ rid₂ wd h hP₁ hP₂ hw hne => by
  obtain ⟨v, hv⟩ := serve_wide g T₁ T₂ ((List.ofFn rid₂).headD 0) wd hw
  let S := streams2 T₁ T₂ ((List.ofFn rid₂).headD 0) v
  have hrun : ∀ ys, (S.prf (label "run") (encode ys)).read 0 64 = mark ys := prf2_run T₁ T₂ ((List.ofFn rid₂).headD 0)
  refine ⟨St2, machTab S g h, machLow2 hrun, does S g h, (·.mover), St2.low, mach_fair S g _, rfl, tied2, fun _ _ _ _ a => a.mem, fun _ => ⟨rfl, rfl, rfl⟩,
    ⟨triPk, ⟨.init, [], ({}, { seeds := triSeed }), ⟨0, by decide⟩⟩, first_mem _ triSeed, tri_keys, rfl, show 6 ≤ 128 - 0 by decide⟩,
    fun l r p m e y z he k hn h2 hr mk d => ?_, fun l r p m e y z he k hr mk d => ?_, fun l r p m e y z he d => next_ok he m d⟩
  · have hT : pickT T₁ T₂ ((List.ofFn rid₂).headD 0) (l.sid.getD 0 0) = T₁ := by
      unfold pickT; rw [if_neg]; rw [hr, getD_head]; exact hne
    have lr : l.sid.length = 64 := by rw [hr]; simp
    by_cases n : l.n = 23
    · obtain ⟨c, hc⟩ := hv l.party
      rw [if_pos n, if_neg (by omega)] at d
      exact wide_ok (S := S) he k n m hc d
    · rw [if_neg n] at d
      refine ⟨⟨z, m.op, m.lo, m.mover⟩, ⟨fun rid => ⟨fun _ wide w => ?_, fun c => (n c).elim⟩, List.prefix_refl _⟩, rfl, le_rfl, le_rfl⟩
      obtain rfl : wide = none := w.resolve_right fun c => n (le_antisymm hn c.2)
      exact plain_ok he h2 m d (arcs hrun (.inl k) hT hP₁ lr m mk _ rid none)
  · obtain ⟨key, hk, k⟩ := k
    have hT : pickT T₁ T₂ ((List.ofFn rid₂).headD 0) (l.sid.getD 0 0) = T₂ := by
      unfold pickT; rw [if_pos]; rw [hr, getD_head]
    have lr : l.sid.length = 64 := by rw [hr]; simp
    refine ⟨⟨z, m.op, m.lo, m.mover⟩, ⟨fun rid => ⟨fun _ wide w => ?_, fun _ c => by unfold IsKey at c; rw [k] at c; cases c⟩, List.prefix_refl _⟩, rfl, le_rfl, le_rfl⟩
    obtain rfl : wide = none := w.resolve_right fun c => by rw [k] at c; cases c.1
    by_cases n : l.n = 2
    · rw [if_neg (by omega)] at d
      exact two_ok he n (by rw [k]; exact congrArg Tri.roundingRow hk) m d
    · exact plain_ok he (fun c => (n c).elim) m d (arcs hrun (.inr ⟨key, hk, k⟩) hT hP₂ lr m mk _ rid none)
end MoulinMajority.Adaptive.OnBytes.Witness.Runs.Sign
