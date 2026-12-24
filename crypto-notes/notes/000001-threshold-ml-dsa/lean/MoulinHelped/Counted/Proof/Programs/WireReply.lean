import MoulinHelped.Counted.Proof.Programs.WireReplyEq
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs.Wire
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {a b i j m m' m'' β π : ℕ} {l : Link G} {s : Wires G}

variable (k)
theorem own_does : Does k (5 * 2 ^ 17) (fun β => such (_root_.Cost.both (wl (G := G) β) (cutRep (G := G))) fun x => Cuts x.1 x.2) (fun x => own x.1 x.2)
    (fun _ _ => any) ⟨45 * 2 ^ 39, 0, 0, 532, 0, 0, 0, 0⟩ := by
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
def peekFee (φ : Fees) (l : Link G) : ℕ := if (l.fast ∧ l.attempts ≠ 0) ∧ l.n = l.start then φ.move / 2 else 0
theorem fees_le (φ : Fees) (h : Waved l) (a b : Bytes) :
    peekFee φ l + oweFee φ { l with sid := a, n := l.n + 1, digest := b } + stepFee φ l ≤ φ.move + 512 * φ.sec := by
  unfold peekFee oweFee stepFee; dsimp only
  by_cases p : l.fast = true ∧ l.attempts ≠ 0
  · rw [if_pos (show l.fast = true ∧ l.runBelow.isRight = true from ⟨p.1, h p.2⟩)]; split_ifs <;> first | omega | simp_all
  · split_ifs <;> first | omega | simp_all
theorem facts_made : Made (2 ^ 19 + 2 ^ 11) fun g => ∀ E β π [Lends E G k β π] δ φ S (x : Link G × Cut G × Wires G × Bytes) w,
    _root_.Cost.both (wl β) (_root_.Cost.both cutRep (_root_.Cost.both (mated β) (sized β))) x w → Loose x.1.task x.2.1 →
    Wt E δ β φ w S (x.1.facts x.2.1 x.2.2.1 x.2.2.2) (maybe noted') S g
      ((⟨31 * 2 ^ 39, 260, 0, 412, 0, 0, 0, 0⟩ : Poly).at β π φ + peekFee φ x.1) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ S x w h lo => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    unfold Link.facts
    apply wLe
    · apply wIte (Ev.wantCode (e := x.1.fast = true ∧ ¬ x.1.attempts = 0))
      swap; · exact fun _ => wLe (wPure evNone) (Nat.le_add_right _ (peekFee φ x.1))
      intro p
      apply wLe (n' := (⟨31 * 2 ^ 39 - 2 ^ 20, 260, 0, 412, 0, 0, 0, 0⟩ : Poly).at β π φ + peekFee φ x.1)
      · apply wOnce (fun r : Broadcast G => if x.1.n = x.1.start then (fun y => some (factsOf x.1.masked x.1.picks r.sum y)) <$>
            down (.peek (x.1.runBelow.elim id id) r) else pure (some (x.1.later r.sum x.2.2.2)))
          ((common_makes k).call (x := (x.1, x.2.1, x.2.2.1, 0, x.2.2.2)) (evSuch lo Ev.want))
        intro r _
        apply wIte Ev.wantCode
        · intro q
          apply wLe (n' := (⟨35 * 2 ^ 37, 2 ^ 3, 0, 0, 0, 0, 0, 0⟩ : Poly).at β π φ + peekFee φ x.1)
          · apply wMap (wPeek (evSpot inferInstance) Ev.want)
            exact fun y => (call1 (f := fun q : (_ × _) × _ × _ => factsOf q.1.1 q.1.2 q.2.1 q.2.2) (factsOf_made.spec E)
              (Ev.want (e := ((x.1.masked, x.1.picks), r.a.sum, y.a)) (r := _root_.Cost.both (_root_.Cost.both masking picking) (_root_.Cost.both vals step)))).tag 1 fun _ q => ⟨rfl, q⟩
          · rw [peekFee, if_pos ⟨p, q⟩]; generalize φ.move / 2 = q
            simp only [Nat.add_comm _ q, Nat.add_left_comm _ q, Nat.add_assoc q]
            exact Nat.add_le_add_left (paid E (by decide +kernel)) q
        · exact fun _ => wLe (wPure (((later_makes k).call (x := (x.1, r.a.sum, x.2.2.2)) Ev.want).tag 1 (r' := maybe noted') (y := some _) fun _ q => ⟨rfl, q⟩)) (Nat.le_add_right _ (peekFee φ x.1))
      · generalize peekFee φ x.1 = q
        simp only [Nat.add_comm _ q, Nat.add_left_comm _ q, Nat.add_assoc q, max_add_add_left]
        exact Nat.add_le_add_left (paid E (by decide +kernel)) q
    · generalize peekFee φ x.1 = q
      simp only [Nat.add_comm _ q, Nat.add_left_comm _ q, Nat.add_assoc q, max_add_add_left]
      exact Nat.add_le_add_left (paid E (by decide +kernel)) q
  · exact Sized.out.trans (by decide +kernel)
abbrev takingCost : Poly := ⟨249 * 2 ^ 40, 27270, 0, 39580, 1, 513, 2566, 0⟩
theorem taking_made : Made (2 ^ 23 + 2 ^ 22) fun g => ∀ E β π [Lends E G k β π] δ φ j (x : Link G × ℕ × Cut G × Wires G × Bytes) w,
    _root_.Cost.both (wl β) (_root_.Cost.both (sized β) (_root_.Cost.both cutRep (_root_.Cost.both (mated β) (sized β)))) x w → x.1.n ≤ j + 17 → Waved x.1 → j < 2 ^ 290 → Cuts x.1 x.2.2.1 →
    Wt E δ β φ w (ready k β j x.2.1 x.1) (taking k x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) out (wires k β (j + 1)) g (takingCost.at β π φ + φ.show) := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ j x w h n wv hj cu => ?_, ?_⟩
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
      apply wNext (wFrom (y := (x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)) (r' := _root_.Cost.both (wl β) (_root_.Cost.both cutRep (_root_.Cost.both (mated β) (sized β)))) Ev.want
        fun u g => (facts_made k).spec E β π δ φ _ _ u g cu.loose); intro m
      apply wNext (r := dig)
      · apply wElim (r' := noted') Ev.want
        exacts [fun _ => wHashes (bitsWide E (by decide +kernel)), fun _ _ => wHashes (bitsWide E (by decide +kernel))]
      intro dg
      apply wOnce (r' := wl β) (x := { x.1 with sid := rid.a, n := x.1.n + 1, digest := dg.a }) (fun l₁ => (if l₁.n = 1 then l₁.keyed k x.2.2.1 x.2.2.2.1
        else pure l₁) >>= fun l₂ => audits x.1.task l₂ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 rid.a bad.a m.a)
      · have : Ev E (pair (pair (pair (pair (pair w u.w) bad.w) rid.w) m.w) dg.w) (x.1.n + 1) cnt _ _ := (Ev.wantCode (e := x.1.n + 1)).as fun _ g =>
          ⟨g.1, g.1 ▸ size_le_of_lt (by omega)⟩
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
      apply wFrom (y := (l₂, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, rid.a, bad.a, m.a))
        (r' := _root_.Cost.both (wl β) (_root_.Cost.both (sized β) (_root_.Cost.both cutRep (_root_.Cost.both (mated β) (_root_.Cost.both (sized β) (_root_.Cost.both dig (_root_.Cost.both seatSet (maybe noted')))))))) Ev.want
      exact fun u g => wLe ((audits_made k).spec E β π δ φ j _ u g (by rw [e]; exact Nat.succ_le_succ n) (by rw [e]; nofun)
        (by rw [e]; exact cu.loose) cu.word (by rw [e]; exact wv) x.1 (by rw [e]; rfl)) (n' := auditsCost.at β π φ + φ.show + oweFee φ { x.1 with sid := [], n := x.1.n + 1, digest := [] } + stepFee φ x.1)
        (by rw [e]; exact le_rfl)
    · refine le_trans (b := ({ takingCost with m := 0, s := 1 } : Poly).at β π φ + φ.show + peekFee φ x.1 +
        oweFee φ { x.1 with sid := [], n := x.1.n + 1, digest := [] } + stepFee φ x.1) ?_
        (by have := fees_le φ wv [] []; simp only [Poly.at, Poly.pure]; omega)
      generalize peekFee φ x.1 = p, stepFee φ x.1 = q, oweFee φ { x.1 with sid := [], n := x.1.n + 1, digest := [] } = o
      simp only [Nat.add_comm _ q, Nat.add_left_comm _ q, Nat.add_assoc q]
      refine Nat.add_le_add_left ?_ q
      simp only [Nat.add_comm _ o, Nat.add_left_comm _ o, Nat.add_assoc o]
      refine Nat.add_le_add_left ?_ o
      simp only [Nat.add_comm _ p, Nat.add_left_comm _ p, Nat.add_assoc p]
      exact Nat.add_le_add_left (paidShow E (by decide +kernel)) p
  · exact Sized.out.trans (by decide +kernel)
theorem reply_made : Made (2 ^ 23 + 2 ^ 22 + 2 ^ 21) fun g => ∀ E β π [Lends E G k β π] δ φ j (x : Link G × ℕ × Bytes × Bytes) w,
    _root_.Cost.both (wl β) (_root_.Cost.both (sized β) (_root_.Cost.both (sized β) (sized β))) x w → x.1.n ≤ j + 17 → Waved x.1 → j < 2 ^ 290 →
    Wt E δ β φ w (ready k β j x.2.1 x.1) (x.1.reply k x.2.1 x.2.2.1 x.2.2.2) out (wires k β (j + 1)) g (replyCost.at β π φ + φ.show) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j x w h n wv hj => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply wLe
    · rw [reply_eq]; apply wGet; intro s
      apply wNeed Ev.wantCode; intro _
      apply wBind (ready k β j x.2.1 x.1)
      · apply wModify; intro z
        exact evSet z.ok.1 rfl n wv (mkLink h.1.2)
      intro u
      apply wElim ((Ev.want (e := (x.1, x.2.2.1, x.2.2.2)) (r := _root_.Cost.both (wl β) (_root_.Cost.both (sized β) (sized β)))).comp fun u g =>
        (cut_made k).spec E β π β _ u L.large.2.2 g)
      · exact fun _ => wFail
      rintro ⟨y, u', g, cu⟩ -
      have : Has _ y u' := ⟨g⟩
      have := evMated (k := k) (E := E) (β := β) (v := pair (pair (pair w s.w) u.w) u') (s := s.a) Ev.want s.ok.1.2
      apply wFrom (y := (x.1, x.2.1, y, s.a, x.2.2.1)) (r' := _root_.Cost.both (wl β) (_root_.Cost.both (sized β) (_root_.Cost.both cutRep (_root_.Cost.both (mated β) (sized β))))) Ev.want
      exact fun u g => (taking_made k).spec E β π δ φ j _ u g n wv hj cu
    · exact paidShow E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs.Wire
