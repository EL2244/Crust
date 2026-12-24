import MoulinHelped.Counted.Proof.Coordinator.GateLong
import MoulinHelped.Counted.Proof.Coordinator.GateWord
open Cost MoulinHelped.Approvals
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters.Gate
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs Function
open Cost.Data (code)
open MoulinHelped.Approvals (D Report File Grant Trace hashed holding certified ownRecord labelOf titleOf pass starting respond)
variable {G : Setup} {E : Library} {δ : ENNReal} {φ : Fees} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b j m n n' n'' s β π : ℕ}
  {S S' : Cost.Rep (Approvals.Hosts G)} {r : Cost.Rep X} {r' : Cost.Rep Y}
theorem dNext' {p : D G X} {q : X → D G Y} (h : Dt E δ β φ v S p r S' c n)
    (h' : ∀ z : Cost.Held r, Dt E δ β φ (pair v z.w) S' (q z.a) r' S' c' n') :
    Dt E δ β φ v S (p >>= q) r' S' (andThen c c') (n + n' + 23) := dBind S' h h'
variable (k : Kit G)

theorem roster_moves : Moves k (2 ^ 13) (moved fun x : ℕ × Bytes => (.committee x.1 x.2 : ByteMove G)) (fun β j _ => stands k β j j)
    (fun x => Approvals.act k (.committee x.1 x.2)) back ⟨33792, 608, 0, 0, 1, 0, 1, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j hj x w h => ?_, ?_⟩
  · dsimp only
    have : Has _ x w := ⟨h.1⟩
    apply dLe
    · apply dNext (dPass (y := x) 2 gotCode rfl h.2 rfl fun _ _ => back_of); intro y
      apply dNext ((roster_does k).call got); intro u
      apply dNext' (r := any); swap
      · intro _; exact dPure got
      apply dModify; intro z
      have Z := ev_snd (E := E) (v := pair (pair w y.w) u.w) z.ok
      exact evState (logRoster (evLogs Z) (x := (x.1, u.a)) (evBoth got got)) ((roster_makes k).call (evOn Z (x := (x.1, u.a))
        (evBoth got got))) (grownUp Z :)
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem stop_moves : Moves k (2 ^ 13) (moved fun x : ℕ => (.abort x : ByteMove G)) (fun β j _ => stands k β j j)
    (fun x => Approvals.act k (.abort x)) back ⟨16896, 9, 0, 1, 1, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j hj x w h => ?_, ?_⟩
  · dsimp only
    have : Has _ x w := ⟨h.1⟩
    apply dLe
    · apply dGet; intro s
      apply dNeed (Ev.caseOption (fun o => ∃ τ ∈ o, τ.live = true) (evTrace (ev_snd s.ok) got) (ev_false (by simp))
        fun z => (evIs gotCode).test (p := z.a.live = true) (by simp)); intro _
      exact dTo (dPass (y := x) 6 gotCode rfl h.2 rfl fun _ _ => back_of)
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def third (d : Bytes) : Option Bytes := (brief d).bind fun y => if y.1.length = 4 then some (y.1.getD 2 []) else none
theorem third_some {d m : Bytes} (h : third d = some m) : ∃ x y z, decodeParts d = some [x, y, m, z] := by
  unfold third brief at h
  rcases e : decodeParts d with _ | _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨u', l⟩⟩⟩⟩⟩ <;> simp_all
theorem third_none {d : Bytes} (h : third d = none) (x y m z) : decodeParts d ≠ some [x, y, m, z] := fun e => by simp [third, brief, e] at h
theorem third_made : Made 5000 fun g => ∀ E a (d : Bytes) w, 2 ^ 20 ≤ a → a < 2 ^ 257 → sized a d w →
    Ev E w (third d) (maybe (sized a)) g (2 ^ 25 + 19264 * a) := by
  apply Exists.intro; refine ⟨fun E a d w l₀ l h => ?_, ?_⟩
  · apply Ev.le
    · apply Ev.caseOption (Option.bind · _) (evBrief (ev_id h) (by omega)) (evEmpty rfl); intro z
      have A := (ev_snd (E := E) (v := w) z.ok).first
      have := evNumber (E := E) (v := pair w z.w) 2
      exact evIte (evSame ((inferInstance : Ev E _ z.a.1.length (upto 7) _ _).as fun _ => upto_sized) (evNumber 4))
        (evSome (evWide (Ev.wantCode (e := z.a.1.getD 2 [])) (by omega))) (evEmpty rfl)
    · simp only [wd_eq, show Nat.size 7 = 3 by decide]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem wave_moves : Moves k (2 ^ 14) (moved fun x : ℕ × Bytes => (.sign x.1 x.2 : ByteMove G)) (fun β j _ => stands k β j j)
    (fun x => Approvals.act k (.sign x.1 x.2)) back ⟨33 * 2 ^ 20, 19456, 0, 2, 1, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j hj x w h => ?_, ?_⟩
  · dsimp only
    have : Has _ x w := ⟨h.1⟩
    apply dLe
    · apply dGet; intro s
      apply dCases (evTrace (ev_snd s.ok) (i := x.1) got)
      · intro q; rw [q]; exact dFail
      intro τ q; rw [q]
      apply dCases ((got (x := x.2)).comp fun u => third_made.spec E β x.2 u L.large.1 L.large.2.2)
      · intro q'
        apply dAs failure
        · split
          · rename_i e; exact absurd (congrArg Prod.snd e) (third_none q' _ _ _ _)
          · rfl
        exact dFail
      intro m q'
      obtain ⟨a, b, b', e⟩ := third_some q'
      rw [e]
      have S := got (E := E) (v := pair (pair (pair w s.w) τ.w) m.w) (x := s.a) (r := stands k β j j)
      have K := got (E := E) (v := pair (pair (pair w s.w) τ.w) m.w) (x := Keeps τ.a) (r := sized 2)
      apply dNeed (evAnd (evIs gotCode) (evAnd (evNot (evIs gotCode)) ((evOr (evNot K) ((okay_makes k).call (evOn S
        (x := (k.host τ.a.party, τ.a.r.name, m.a)) (evBoth (evHost (h := gotCode)) (evBoth (evName got) got))))).test
          (p' := Keeps τ.a → (k.host τ.a.party, τ.a.r.name, m.a) ∈ s.a.approved) imp_iff_not_or.symm))); intro g
      apply dAs ((if Keeps τ.a then set { s.a with opened := (τ.a.party, m.a) :: s.a.opened } else pure ()) >>= fun _ => _)
      · unfold Keeps; split_ifs; exacts [rfl, rfl]
      apply dBind (stands k β (j + 1) j) (r := any)
      · exact dIte K (fun _ => dSet (evState (logOpened (evLogs S) (x := (τ.a.party, m.a)) (evBoth got got)) (evTabs S) (s.ok.2.2 :)))
          fun _ => dPure (evEmpty trivial)
      intro u
      apply dNext (dPass (y := x) 7 gotCode rfl h.2 rfl fun _ _ => back_of); intro y
      apply dNext' (r := any); swap
      · intro _; exact dPure got
      apply dModify; intro z
      have Z := ev_snd (E := E) (v := pair (pair (pair (pair (pair w s.w) τ.w) m.w) u.w) y.w) z.ok
      have l := z.ok.2.2
      refine evState (evLogs Z) ((push_makes k).call (evOn Z (x := τ.a) got ⟨g.1, by have := l.1; dsimp only; omega⟩))
        ⟨by have := l.1; simp only [List.length_append, List.length_singleton]; omega, fun t p => ?_⟩
      exact ((List.mem_append.1 p).elim (l.2 t) fun p => List.mem_singleton.1 p ▸ s.ok.2.2.2 _ (List.mem_of_getElem? q)).trans j.le_succ
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Gate
