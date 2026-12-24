-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.WireReply`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.WireReplyEq
namespace MoulinMajority.Adaptive.OnBytes.Code
export MoulinMajority.Counted.Programs (many_imp size_le_of_lt)
end MoulinMajority.Adaptive.OnBytes.Code
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.OnBytes.Code.Wire
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {a b i j m m' m'' β π : ℕ} {l : Link G} {s : Wires G}

variable (k)
theorem own_does : Does k (2 ^ 18 + 2 ^ 17) (fun β => such (Cost.both (wl (G := G) β) (cutRep (G := G))) fun x => Cuts x.1 x.2) (fun x => own x.1 x.2)
    (fun _ _ => any) ⟨45 * 2 ^ 39, 0, 0, 12, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ S x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    apply wLe
    · beta_reduce; unfold own; apply wElim inferInstance
      · exact fun _ => wPure Ev.want
      intro y e
      rw [entry_eq, if_neg (mt octets_iff.1 (by simp [(h.2.listed _ _ e).2.1]))]
      apply wNext (wPure evPlain); intro z
      apply wNeed Ev.wantCode; exact fun _ => wPure Ev.want
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
abbrev takingCost : Poly := ⟨29 * 2 ^ 43, 53 * 2 ^ 9, 0, 39 * 2 ^ 10, 1, 1, 2567, 0⟩
theorem taking_made : Made (2 ^ 23 + 2 ^ 21) fun g => ∀ E β π [Lends E G k β π] δ φ j (x : Link G × ℕ × Cut G × Wires G × Bytes) w,
    Cost.both (wl β) (Cost.both (sized β) (Cost.both cutRep (Cost.both (mated β) (sized β)))) x w → Aged j x.1 → j < 2 ^ 290 → Cuts x.1 x.2.2.1 →
    Wt E δ β φ w (ready k β j x.2.1 x.1) (taking k x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) out (wires k β (j + 1)) g (takingCost.at β π φ + φ.show) := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ j x w h n hj cu => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply wLe
    · unfold taking; apply wNext ((own_does k).call (x := (x.1, x.2.2.1)) (evSuch cu Ev.want)); intro u
      apply wNext ((spoiled_does k).call (x := (x.1, x.2.2.1)) (evSuch cu Ev.want)); intro bad
      apply wNext (r := dig)
      · apply wIte Ev.wantCode
        · intro n0
          have := evStrings (E := E) (v := pair (pair w u.w) bad.w) (l := (seats x.1.task).map fun j => x.2.2.1.bytes j) (b := 514) (k := 256)
            ((inferInstance : Ev E _ _ (many _ 256) _ _).as fun _ g => (many_imp g fun y m _ p => by
              obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
              refine sized_pack.2 ⟨(sized_pack.1 p).1, ?_⟩
              unfold Cut.bytes; cases e : x.2.2.1.listed j
              exacts [by simp, by have := (cu.listed _ _ e).2.2.2.1 n0; simp only [Option.elim]; omega]).le g.1)
          exact wHashes (bitsWide E (by decide +kernel))
        · exact fun _ => wPure Ev.want
      intro rid
      apply wNext (wHashes (bitsWide E (by decide +kernel))); intro dg
      apply wOnce (r' := wl β) (x := { x.1 with sid := rid.a, n := x.1.n + 1, digest := dg.a }) (fun l₁ => (if l₁.n = 1 then l₁.keyed k x.2.2.1 x.2.2.2.1
        else pure l₁) >>= fun l₂ => audits k x.1.task l₂ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 rid.a bad.a)
      · have : Ev E (pair (pair (pair (pair w u.w) bad.w) rid.w) dg.w) (x.1.n + 1) cnt _ _ := (Ev.wantCode (e := x.1.n + 1)).as fun _ g =>
          ⟨g.1, g.1 ▸ size_le_of_lt (by have := n.1; omega)⟩
        exact mkLink ⟨h.1.2.1, nofun, h.1.2.2.2⟩
      intro l el
      apply wNext (r := such (wl β) (Same l.a))
      · apply wIte Ev.wantCode
        · intro n1
          exact (keyed_does k).call (x := (l.a, x.2.2.1, x.2.2.2.1)) (evSuch (fun z m => (cu.ps z m).2.1 (by rw [el] at n1; simpa using n1)) Ev.want)
        · exact fun _ => wPure (evSuch ⟨_, _, _, rfl⟩ Ev.want)
      rintro ⟨l₂, u₂, g, p, q, r, e⟩
      have : Has _ l₂ u₂ := ⟨g⟩
      rw [el] at e
      rw [show x.1.task = l₂.task by rw [e]]
      apply wFrom (y := (l₂, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, rid.a, bad.a))
        (r' := Cost.both (wl β) (Cost.both (sized β) (Cost.both cutRep (Cost.both (mated β) (Cost.both (sized β) (Cost.both dig seatSet)))))) Ev.want
      exact fun u g => (audits_made k).spec E β π δ φ j _ u g (by rw [e]; exact Nat.succ_le_succ n.1) (by rw [e]; nofun) (by rw [e]; simpa using n.2)
        (by rw [e]; exact cu.loose) cu.word x.1 (by rw [e]; rfl)
    · exact paidShow E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem reply_made : Made (2 ^ 23 + 2 ^ 22) fun g => ∀ E β π [Lends E G k β π] δ φ j (x : Link G × ℕ × Bytes × Bytes) w,
    Cost.both (wl β) (Cost.both (sized β) (Cost.both (sized β) (sized β))) x w → Aged j x.1 → j < 2 ^ 290 →
    Wt E δ β φ w (ready k β j x.2.1 x.1) (x.1.reply k x.2.1 x.2.2.1 x.2.2.2) out (wires k β (j + 1)) g (replyCost.at β π φ + φ.show) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j x w h n hj => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply wLe
    · rw [reply_eq]; apply wGet; intro s
      apply wNeed Ev.wantCode; intro _
      apply wBind (ready k β j x.2.1 x.1)
      · apply wModify 0 (fun s t u => pot_ready (by rfl) s t u.1); intro z
        exact evSet z.ok.1 rfl n (mkLink h.1.2)
      intro u
      apply wElim ((Ev.want (e := (x.1, x.2.2.1, x.2.2.2)) (r := Cost.both (wl β) (Cost.both (sized β) (sized β)))).comp fun u g =>
        (cut_made k).spec E β π β _ u L.large.2.2 g)
      · exact fun _ => wFail
      rintro ⟨y, u', g, cu⟩ -
      have : Has _ y u' := ⟨g⟩
      have := evMated (k := k) (E := E) (β := β) (v := pair (pair (pair w s.w) u.w) u') (s := s.a) Ev.want s.ok.1.2
      apply wFrom (y := (x.1, x.2.1, y, s.a, x.2.2.1)) (r' := Cost.both (wl β) (Cost.both (sized β) (Cost.both cutRep (Cost.both (mated β) (sized β))))) Ev.want
      exact fun u g => (taking_made k).spec E β π δ φ j _ u g n hj cu
    · exact paidShow E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Wire
