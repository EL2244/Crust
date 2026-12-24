-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.WireWave`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.WireAct
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.WireOpen
namespace MoulinMajority.Adaptive.OnBytes.Code
export MoulinMajority.Counted.Programs (counted_val)
namespace Wire
export MoulinMajority.Counted.Programs.Wire (cells_made)
end Wire
end MoulinMajority.Adaptive.OnBytes.Code
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.OnBytes.Code.Wire
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' n β π : ℕ} {l : Link G} {s : Wires G}

instance {y : Bytes} [h : Ev E v (y.drop 1) (sized a) c m] : Ev E v y.tail (sized a) c m := List.drop_one ▸ h
def appended (s : Wires G) (b : Message G) (l : Link G) : W G Bytes := set { s with links := s.links ++ [l] } >>= fun _ => l.put s.links.length (.sent b)
def waves (s : Wires G) (l : Link G) (p : List Bytes) (e : ℕ) : W G Bytes :=
  need' (p.getD 0 [] = l.sid ∧ p.getD 1 [] = le 1 (p.getD 1 []).tail.length ++ (p.getD 1 []).tail) >>= fun _ =>
  down .look >>= fun y => down (.sign e ((p.getD 1 []).tail.map (·.val)) (p.getD 2 [])) >>= fun x =>
  (sentOf x).elim failure fun b => Hash "sign" [l.digest, p.getD 1 [], p.getD 2 []] >>= fun dg =>
  appended s b { l with runBelow := .inr y.1.length, digest := dg, start := l.n, attempts := (p.getD 1 []).tail.length, live := 0, picks := [] }
theorem wave_eq (i : ℕ) (d : Bytes) : act k (.sign i d) = MonadState.get >>= fun s => s.links[i]?.elim failure fun l => (few d).elim failure fun p =>
    if p.length = 3 then l.runBelow.getRight?.elim failure (waves s l p) else failure := by
  simp only [act]; congr 1; funext s
  cases s.links[i]? with
  | none => rfl
  | some l =>
    unfold few
    rcases decodeParts d with _ | _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, p⟩⟩⟩⟩ <;> try rfl
    · rcases l with ⟨_, _, _, e | e⟩; · rfl
      simp only [Option.filter, List.length_cons, List.length_nil, Option.elim, waves, Sum.getRight?_inr, List.getD_cons_zero, List.getD_cons_succ,
        ← counted_val]
      simp only [show decide (0 + 1 + 1 + 1 ≤ 8) = true from rfl, if_true, map_eq_pure_bind, Common.bind_assoc, pure_bind]
      congr 1; funext _; congr 1; funext _; congr 1; funext x; cases x <;> rfl
    · simp only [Option.filter]; split_ifs <;> first | rfl | simp_all
variable (k)
abbrev waveCost : Poly := ⟨13 * 2 ^ 43, 21 * 2 ^ 12, 0, 56 * 2 ^ 8, 1, 0, 1282, 0⟩
theorem wave_moves : MovesAhead k (2 ^ 22) (fun β => Cost.both (sized (α := ℕ) β) (sized (α := Bytes) β)) (fun x => .sign x.1 x.2) waveCost := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j x w h hj => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have := L.large.1
    apply wLe
    · beta_reduce; rw [wave_eq]; apply wGet; intro s
      apply wElim inferInstance
      · exact fun _ => wFail
      intro l e; apply wElim (few_ev k Ev.want)
      · exact fun _ => wFail
      intro p _; apply wIte Ev.wantCode
      swap; · exact fun _ => wFail
      intro _; apply wElim (r' := cnt) (Ev.into' inferInstance)
      · exact fun _ => wFail
      intro i ei; unfold waves
      apply wNeed Ev.wantCode; intro _; apply wNext wLook; intro y
      apply wNext (wWave Ev.want ((Ev.within Ev.wantCode (by omega)).comp fun u => cells_made.spec E β _ u L.large.2.2) (Ev.within Ev.wantCode (by omega)))
      rintro ⟨z, uz, gz, ez⟩
      have : Has _ z uz := ⟨gz⟩
      apply wElim (evSent Ev.want)
      · exact fun _ => wFail
      intro b eb
      have ok := (ez b.a (by cases z <;> cases eb; rfl)).1
      apply wNext (wHashes (bitsWide E (by decide +kernel))); intro dg
      have old := s.ok.2.2.1 _ (List.mem_of_getElem? e)
      apply wOnce (appended s.a b.a) (r' := wl β)
      · have := evInr (E := E) (v := pair (pair (pair (pair (pair (pair (pair (pair w s.w) l.w) p.w) i.w) y.w) uz) b.w) dg.w) (x := y.a.1.length) Ev.want
        have : Ev E (pair (pair (pair (pair (pair (pair (pair (pair w s.w) l.w) p.w) i.w) y.w) uz) b.w) dg.w) (p.a.getD 1 []).tail.length (upto 32) _ _ :=
          Ev.wantCode.upto (by simpa using ok)
        exact have r : l.a.runBelow.isRight := by revert ei; cases l.a.runBelow <;> simp
          mkLink ⟨l.ok.2.1.imp_right fun g => ⟨rfl, g.2⟩, fun n => by have := (l.ok.2.2.1 n).2; revert r this; cases l.a.runBelow <;> simp,
            fun _ => l.ok.2.2.2 r⟩
      intro l' el; unfold appended; apply wBind (ready k β (j + 1) s.a.links.length l'.a)
      · exact wSet φ.ahead (fun _ _ u => by rw [u.2]; exact pot_push (origin_few (E := E) l'.ok))
          (evPush s.ok.2 hj (by rw [el]; exact old.1.mono (Nat.le_succ _)) (by rw [el]; exact old.2) Ev.want)
      intro u
      apply wFrom (y := (l'.a, s.a.links.length, Response.sent b.a)) (r' := Cost.both (wl β) (Cost.both (sized β) said))
        (evBoth Ev.want (evBoth (Ev.within Ev.wantCode (by omega)) Ev.want))
      exact fun u g => (put_made k).spec E β π δ φ (j + 1) _ u g (by rw [el]; exact old.1.mono (Nat.le_succ _)) l'.a rfl
    · exact paidAhead E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem start_moves : MovesAhead k (2 ^ 22) (fun β => Cost.both (sized (α := Party G) β) (sized (α := Bytes) β)) (fun x => .start x.1 x.2) openCost :=
  ⟨_, fun E β π _ δ φ j x w h hj => (opening_made k).spec E β π δ φ j x w h hj, Sized.out⟩

end MoulinMajority.Adaptive.OnBytes.Code.Wire
