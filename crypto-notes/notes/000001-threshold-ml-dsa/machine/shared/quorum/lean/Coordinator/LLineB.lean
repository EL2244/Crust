import Coordinator.LLineA
import Coordinator.LLedger
import Moulin.JStepH
import Moulin.NEnd
import Honest.BCall
/-! The line on the code follows the specification. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open Skel Skel.Prog Orc E2E.RO Fields Spec Lang Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop}
  {W : Num → Com} {hW : ∀ d, (W d).Fit} {O : Oracle} {o : Ops} {w : World Store} {U : Setup} {P : SP} {h : Nat}
def ansOf : Threshold.Ans → Bytes | .seen e => heard e | _ => []
theorem run_along {Q : Proc Store} {k : Call} {priv r : Bytes} (put) (fl : w.flag = false) :
    let l := marks O (code k.e) [Q.store.1, Q.store.2, k.inp, k.msg, priv, k.coins]
    Ev.fault ∉ l → orderly l → replies l = [(r, [])] → ∃ a w' v, Gives O (w.run (codeMachine code) Q k priv put) (a, w') ∧ ansOf a = r ∧ w'.flag = false ∧
      w'.procs = put ((stored l).getD Q.store) v := by
  intro l h1 h2 h3
  obtain ⟨e1, e2, e3⟩ := events_of h1 h2 h3
  refine ⟨_, _, _, (events_gives O _ _).map _, ?_, ?_, by rw [← e2]⟩
  · rw [← e1, ansOf, heard, heard, replies_see]; cases replies _ <;> rfl
  · have := not_or.1 e3
    simp only [fl, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨Bool.eq_false_iff.2 this.1, this.2⟩
/-- What the walk keeps of a process of a batch. -/
def Plain (U : Setup) (P : SP) : Prop := SInv U P ∧ P.hd.kind = .batch ∧ Hon.Seeded P ∧ ∀ x ∈ P.rk, IsBytes x.2
open Hon.Cf in
theorem plain_reply (k : P.hd.kind = .batch) (x sum rc) : (reply o U P x sum rc).2.2 = none ∧ (reply o U P x sum rc).2.1.rk = P.rk := by
  let Q := fun r : Res => r.2.2 = none ∧ r.2.1.rk = P.rk
  have hr : ∀ j, Q (refuse P j) := fun _ => ⟨rfl, rfl⟩
  show Q _
  unfold Spec.reply
  split
  · unfold Spec.run
    refine iteInduction (motive := Q) (fun _ => ⟨rfl, rfl⟩) fun _ => on_receive hr fun c th => iteInduction (motive := Q) (fun _ => hr _) fun _ => ?_
    dsimp only
    split
    · exact ⟨rfl, rfl⟩
    · unfold Spec.passed; simp only [k]; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · simp only [k]
    unfold Spec.batch
    exact iteInduction (motive := Q) (fun _ => ⟨rfl, rfl⟩) fun _ => on_receive hr fun c th => iteInduction (motive := Q)
      (fun _ => on_spread hr fun _ => ⟨rfl, rfl⟩) fun _ => on_echo hr fun _ => ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem plain_call (k : Plain U P) {e : Entry} (he : e ∈ [Entry.first, .step, .handed, .close]) (inp : Bytes) : let r := call o U P e inp []
    r.2.2 = none ∧ IsBytes (outOf r.1) ∧ (e ∈ [Entry.first, .step] → Plain U r.2.1) := by
  obtain ⟨k1, k2, k3, k4⟩ := k
  let Q := fun r : Res => r.2.2 = none ∧ ∀ x ∈ r.2.1.rk, IsBytes x.2
  let Z := fun r : Res => r.2.2 = none ∧ IsBytes (outOf r.1)
  have two : e ∈ [Entry.first, .step, .begin, .assist] → Q (call o U P e inp []) → let r := call o U P e inp []
      r.2.2 = none ∧ IsBytes (outOf r.1) ∧ (e ∈ [Entry.first, .step] → Plain U r.2.1) := fun m q =>
    have f := Hon.call_facts o U k3 m inp []
    ⟨q.1, f.1, fun _ => ⟨sinv_call k1 .., (call_keeps k1 ..).2.1 ▸ k2, f.2.1, q.2⟩⟩
  have s : Q (still P) := ⟨rfl, k4⟩
  have z : Z (still P) := ⟨rfl, nofun⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · refine two (by decide) (iteInduction (motive := Q) (fun _ => s) fun _ => iteInduction (motive := Q) (fun _ => s) fun _ =>
      iteInduction (motive := Q) (fun _ => s) fun _ => iteInduction (motive := Q) (fun _ => s) fun _ => ?_)
    dsimp only
    split
    · exact ⟨rfl, fun x m => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; exact Hon.Cf.big _ _⟩
    · exact s
  · refine two (by decide) (iteInduction (motive := Q) (fun _ => s) fun _ => ?_)
    split
    · exact ⟨(plain_reply k2 ..).1, (plain_reply k2 ..).2 ▸ k4⟩
    · exact s
  · have : Z (call o U P .handed inp []) := iteInduction (motive := Z) (fun _ => z) fun _ => iteInduction (motive := Z) (fun _ =>
      iteInduction (motive := Z) (fun _ => z) fun _ => ⟨rfl, (Hon.Cf.k_refuse rfl rfl _).1⟩) fun _ => z
    exact ⟨this.1, this.2, fun m => absurd m (by decide)⟩
  · have : Z (call o U P .close inp []) := iteInduction (motive := Z) (fun _ => z) fun _ => by
      split
      · exact iteInduction (motive := Z) (fun _ => iteInduction (motive := Z) (fun _ => z) fun _ => ⟨rfl, Hon.Cf.sealed_bytes _ _ _ _ _ fun v m =>
          (List.mem_append.1 m).elim (k3 v) fun m => by obtain ⟨j, a, rfl⟩ := List.mem_map.1 m; exact k4 j a⟩) fun _ => z
      · exact z
    exact ⟨this.1, this.2, fun m => absurd m (by decide)⟩
/-- Process h stands for x, or is missing. -/
def Sits (R : Option SP → Store → Prop) (U : Setup) (w : World Store) (h : Nat) (x : Option SP) : Prop := w.flag = false ∧
  (∀ P, x = some P → Plain U P) ∧ (w.procs[h]? = none ∧ x = none ∨ ∃ Q, w.procs[h]? = some Q ∧ R x Q.store)
theorem call_along (hR : Refines code room Rep) (T : Tied O o) {x : Option SP} (s : Sits (Rep W (setup W hW) o) (setup W hW) w h x) {e : Entry}
    (he : e ∈ [Entry.first, .step, .handed, .close]) (inp : Octets) : let r := fun P => call o (setup W hW) P e inp.nat []
    ∃ a w', Gives O (step (codeMachine code) W w (.call h e inp [])) (a, w') ∧ ansOf a = x.elim [] (fun P => outOf (r P).1) ∧ w'.flag = false ∧
      (e ∈ [Entry.first, .step] → Sits (Rep W (setup W hW) o) (setup W hW) w' h (x.map fun P => (r P).2.1)) := by
  intro r
  obtain ⟨s1, s2, ⟨s3, rfl⟩ | ⟨Q, s3, s4⟩⟩ := s
  · exact ⟨.seen [], w, by simp only [step, s3]; rfl, rfl, s1, fun _ => ⟨s1, nofun, .inl ⟨s3, rfl⟩⟩⟩
  have he' : e ∈ [Entry.first, .step, .begin, .phase, .close, .handed, .free, .assist] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> decide
  have k := hR.call W hW O o T e he' inp.nat [] Q.store (bytes_nat _) nofun
  have fin : ∀ {r'} {y : Option SP}, (e ∈ [Entry.first, .step] → ∀ P, y = some P → Plain (setup W hW) P) →
      let l := marks O (code e) [Q.store.1, Q.store.2, inp.nat, [], [], []]
      Ev.fault ∉ l → orderly l → replies l = [(r', [])] → Rep W (setup W hW) o y ((stored l).getD Q.store) →
      ∃ a w', Gives O (step (codeMachine code) W w (.call h e inp [])) (a, w') ∧ ansOf a = r' ∧ w'.flag = false ∧
        (e ∈ [Entry.first, .step] → Sits (Rep W (setup W hW) o) (setup W hW) w' h y) := fun p l1 l2 l3 l4 => by
    simp only [step, s3, if_pos he']
    obtain ⟨a, w', v, g1, g2, g3, g4⟩ := run_along (Q := Q) (k := ⟨e, 0, inp.nat, [], []⟩) (priv := []) _ s1 l1 l2 l3
    refine ⟨a, w', g1, g2, g3, fun m => ⟨g3, p m, .inr ⟨_, by rw [g4]; exact List.getElem?_set_self (st_lt_of_get s3), ?_⟩⟩⟩
    split <;> exact l4
  cases x with
  | none => have I := k.1 s4; exact fin (fun _ => nofun) I.fault I.order I.reply I.next
  | some P =>
    have A := k.2 P s4
    have p := plain_call (o := o) (s2 P rfl) he inp.nat
    exact fin (fun m _ v => Option.some.inj v ▸ p.2.2 m) A.fault A.order (by have := A.reply; rwa [p.1] at this) A.next
theorem along_snoc {cs : List (Cmd XQ)} {k : Cmd XQ} {as w' a w''} (g : Gives O (along code W w cs) (as, w'))
    (g' : Gives O (step (codeMachine code) W w' k) (a, w'')) : Gives O (along code W w (cs ++ [k])) (as ++ [ansOf a], w'') := by
  unfold along at *
  rw [List.foldlM_append]
  exact g.bind ((g'.map _).bind rfl)
theorem line_along (hR : Refines code room Rep) (T : Tied O o) {k a w'} {x : Option SP} (g : Gives O (step (codeMachine code) W w k) (a, w'))
    (s : Sits (Rep W (setup W hW) o) (setup W hW) w' h x) (e : ansOf a = x.elim [] (bytesOf ·.nonce)) (d f hd) (y : Nat → Octets) : ∀ n,
    let c : Lot := ⟨W, hW, d, f, hd⟩; ∃ w'', Gives O (along code W w (k :: tab n fun u => .call h (entryAt u) (y u) []))
      (tab (n + 1) fun u => x.elim [] fun P => ansAt o c P (fun u => (y u).nat) u, w'') ∧
      Sits (Rep W (setup W hW) o) (setup W hW) w'' h (x.map fun P => stAt o c P (fun u => (y u).nat) n) ∧
      ∀ u, u ≤ n → IsBytes (x.elim [] fun P => ansAt o c P (fun u => (y u).nat) u)
  | 0 => by
    refine ⟨w', ?_, by cases x <;> exact s, fun u m => ?_⟩
    · have := along_snoc (cs := []) (as := []) (w := w) rfl g; rw [e] at this; exact this
    · obtain rfl : u = 0 := by omega
      cases x; exact nofun; exact Pf.bytesOf_lt _
  | n + 1 => by
    obtain ⟨w₁, g1, s1, b1⟩ := line_along hR T g s e d f hd y n
    have m : entryAt n ∈ [Entry.first, .step] := by unfold entryAt; split <;> decide
    have m' : entryAt n ∈ [Entry.first, .step, .handed, .close] := by unfold entryAt; split <;> decide
    obtain ⟨a', w₂, g2, e2, -, s2⟩ := call_along hR T s1 m' (y n)
    have := along_snoc g1 g2
    rw [e2] at this
    refine ⟨w₂, ?_, by cases x <;> exact s2 m, fun u v => ?_⟩
    · rw [tab, tab, List.range_succ (n := n + 1), List.range_succ (n := n), List.map_append, List.map_append (l₂ := [n + 1]), ← List.range_succ]
      cases x <;> exact this
    · by_cases q : u ≤ n
      · exact b1 u q
      obtain rfl : u = n + 1 := by omega
      cases x; exact nofun; exact (plain_call (s1.2.1 _ rfl) m' _).2.1
end Threshold.Moulin.Out.L
