import MoulinHelped.Counted.Proof.Programs.SeatBuild
import MoulinHelped.Counted.Proof.Programs.SeatKey
import MoulinHelped.Counted.Proof.Programs.WireOwed
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs.Wire
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' β π : ℕ} {l : Link G} {s : Wires G}

abbrev Look (G : Setup) := List Step × List (Party G × KeyInfo)
def atOf (l : Link G) (before now : Look G) : ℕ ⊕ ℕ := if before.1.length < now.1.length then .inr before.1.length else l.runBelow
def noted (l : Link G) (now : Look G) (s : Wires G) : Wires G :=
  now.2.head?.elim s fun y => { s with stored := (l.party, l.digest, y.2, l.keys) :: s.stored }
def turns (l : Link G) (before now : Look G) : Prop := before.1.length < now.1.length ∧ ¬ l.task.slots = 0
instance {y z : Look G} [h : Ev E v (y.1.length < z.1.length ∧ ¬ l.task.slots = 0) (sized a) c m] : Ev E v (turns l y z) (sized a) c m := h
def turned (l : Link G) (P : Prop) (a : ℕ ⊕ ℕ) (p q : ℕ) (y : Bytes) : Link G :=
  { l with task := if P then l.task.afterCommit else l.task, n := if P then 17 else l.n, runBelow := a, live := p, taken := q, picks := y }
theorem Sane.turn (h : Sane l) (n0 : l.n ≠ 0) (y z : Look G) (p q : ℕ) (x : Bytes) : Sane (turned l (turns l y z) (atOf l y z) p q x) := by
  unfold Sane turned atOf; dsimp only
  by_cases P : turns l y z
  · simp only [if_pos P, if_pos P.1]; exact ⟨.inr ⟨rfl, (after_new _).trans (new_of_packed P.2)⟩, nofun, fun _ => after_k _⟩
  simp only [if_neg P]; split_ifs with e
  · exact ⟨h.1.imp_right fun u => ⟨rfl, u.2⟩, fun u => (n0 u).elim, fun _ => not_not.1 fun g => P ⟨e, g⟩⟩
  · exact ⟨h.1, fun u => (n0 u).elim, h.2.2⟩
def stepped (l : Link G) (i : ℕ) (r : Broadcast G) (p : Private G) : W G Bytes :=
  down .look >>= fun before => down (.step l r p) >>= fun said => down .look >>= fun now =>
  (if before.2.length < now.2.length then modify (noted l now) else pure ()) >>= fun _ =>
  (turned l (turns l before now) (atOf l before now) (liveOf l (atOf l before now) now)
    (takenOf l.task r.list (liveOf l (atOf l before now) now)) (picksOf (atOf l before now) now)).put i (l.deposits said)
def marked (l : Link G) (x : Cut G) (r : Broadcast G) : Link G :=
  { l with ditherSalt := if l.n = 2 then x.word else l.ditherSalt, audited := if l.n = 3 then r.audited else l.audited
           masked := if l.n = 19 ∧ l.attempts = 0 ∧ ¬ l.task.attempts = 0 then decoded l.task r.list else l.masked }
def audits (t : Task G) (l : Link G) (i : ℕ) (x : Cut G) (s : Wires G) (y rid : Bytes) (bad : Finset (Party G)) (m : Option Bytes) : W G Bytes :=
  (if l.n = 3 ∧ ¬ t.attempts = 0 then down (.sec (.ask (.g (label "audit") (encode [rid, x.word])))) else pure 0) >>= fun a =>
  (fun r => (marked l x r).owing (MoulinHelped.marked m r) >>= fun l' => stepped l' i (MoulinHelped.marked m r) ⟨fun _ => none, l'.received x, bad⟩) (l.common x s a y)
def own (l : Link G) (x : Cut G) : W G Unit := (x.listed l.party).elim (pure ()) fun y => l.entry l.last y.1 >>= fun e => need' (y.2 = e) >>= fun _ => pure ()
def taking (k : Kit G) (l : Link G) (i : ℕ) (x : Cut G) (s : Wires G) (y : Bytes) : W G Bytes :=
  own l x >>= fun _ => l.spoiled x >>= fun bad =>
  (if l.n = 0 then Hash "rid" (l.parts ++ (seats l.task).map fun j => x.bytes j) else pure l.sid) >>= fun rid =>
  l.facts x s y >>= fun m => m.elim (Hash "view" [if l.n = 0 then rid else l.digest, y]) (fun p => Hash "mask" [if l.n = 0 then rid else l.digest, p, y]) >>= fun dg =>
  (fun l₁ : Link G => (if l₁.n = 1 then l₁.keyed k x s else pure l₁) >>= fun l₂ => audits l.task l₂ i x s y rid bad m) { l with sid := rid, n := l.n + 1, digest := dg }
theorem noted_eq (now : Look G) : (fun s : Wires G => { s with stored := (now.2.take 1).map (fun y => (l.party, l.digest, y.2, l.keys)) ++ s.stored }) = noted l now := by
  funext s; unfold noted; cases now.2 <;> rfl
theorem live_eq (a : ℕ ⊕ ℕ) (now : Look G) : (match a.getRight?.bind (now.1[·]?) with
    | some (.testValue y) => (List.range 32).countP (y · ≠ none) | _ => l.live) = liveOf l a now := by
  unfold liveOf; rcases a.getRight?.bind _ with _ | x
  · rfl
  · cases x <;> rfl
theorem picks_eq (a : ℕ ⊕ ℕ) (now : Look G) : (match a.getRight?.bind (now.1[·]?) with
    | some (.testValue y) => (List.range 32).flatMap fun τ => (y τ).elim [] fun c => List.ofFn fun e => Fin.ofNat 256 (c e % 3).toNat | _ => []) =
    picksOf a now := by
  unfold picksOf; rcases a.getRight?.bind _ with _ | x
  · rfl
  · cases x <;> rfl
abbrev replyCost : Poly := ⟨265 * 2 ^ 40, 63 * 2 ^ 10, 0, 45 * 2 ^ 10, 1, 513, 2566, 0⟩
abbrev steppedCost : Poly := ⟨141 * 2 ^ 40, 21 * 2 ^ 9, 0, 15500, 0, 0, 1282, 0⟩
instance : _root_.Cost.Sub (ready k β j i l) (ready k β (j + 1) i l) := ⟨fun _ _ h => ⟨h.1.mono (Nat.le_succ _), h.2⟩⟩
instance {x : Broadcast G} [h : Ev E v x (common β) c m] : Ev E v x.list (sparse 0 vals) (.comp (placeCode 2) c) (m + 6) :=
  h.place 2 fun _ ⟨_, _, _, _, _, _, _, _, _, e, u⟩ => e ▸ u.2.2.1
instance {x : Broadcast G} [h : Ev E v x (common β) c m] : Ev E v x.audited picked (.comp (placeCode 5) c) (m + 12) :=
  h.place 5 fun _ ⟨_, _, _, _, _, _, _, _, _, e, u⟩ => e ▸ u.2.2.2.2.2.1
variable (k)
theorem turned_makes : Makes k (5 * 2 ^ 12) (fun β => such (_root_.Cost.both (wl (G := G) β) (_root_.Cost.both (sized (α := Prop) 2) (_root_.Cost.both spot (_root_.Cost.both (upto 32) (_root_.Cost.both (upto 32) picking)))))
    fun x => Sane (turned x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)) (fun x => turned x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) (fun β _ => wl β)
    ⟨17 * 2 ^ 24, 0, 0, 132, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    have T : Ev E w (if x.2.1 then x.1.task.afterCommit else x.1.task) task _ _ := (Ev.wantCode (e := x.2.1)).branch (fun _ => test_zero)
      (fun g => (inferInstance : Ev E w x.1.task.afterCommit task _ _).as fun _ u => by rwa [if_pos g])
      fun g => (inferInstance : Ev E w x.1.task task _ _).as fun _ u => by rwa [if_neg g]
    have N : Ev E w (if x.2.1 then 17 else x.1.n) cnt _ _ := (Ev.wantCode (e := x.2.1)).branch (fun _ => test_zero)
      (fun g => (ev_num 17 301).as fun _ u => by rwa [if_pos g]) fun g => (inferInstance : Ev E w x.1.n cnt _ _).as fun _ u => by rwa [if_neg g]
    apply Ev.le
    · exact mkLink h.2
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem stepped_made : Made (2 ^ 22) fun g => ∀ E β π [Lends E G k β π] δ φ j (x : Link G × ℕ × Broadcast G × Private G) w,
    _root_.Cost.both (wl β) (_root_.Cost.both (sized β) (_root_.Cost.both (common β) (privAt x.1))) x w → x.1.n ≤ j + 18 → x.1.n ≠ 0 → Brief x.2.2.1.list → Waved x.1 → ∀ l₀, core l₀ = core x.1 →
    Wt E δ β φ w (ready k β j x.2.1 l₀) (stepped x.1 x.2.1 x.2.2.1 x.2.2.2) out (wires k β (j + 1)) g (steppedCost.at β π φ + φ.show + stepFee φ x.1) := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ j x w h hn n0 br wv l₀ e => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply wLe
    · beta_reduce; unfold stepped; apply wNext wLook; intro before
      apply wNext (wStep (evTrim Ev.want) Ev.want Ev.want Ev.want); intro said
      apply wNext wLook; intro now
      apply wBind (ready k β (j + 1) x.2.1 l₀) (r := any)
      · apply wIte Ev.wantCode
        · intro _; apply wModify; intro z; unfold noted
          apply evElim' inferInstance
          · exact (ev_snd z.ok).as fun _ => Sub.out _ _
          · exact fun y => ((rec_makes k).call (x := (z.a, x.1.party, x.1.digest, y.a.2, x.1.keys)) Ev.want).as fun _ u =>
              ⟨⟨u, z.ok.1.2.1.trans (Nat.le_succ _), fun l m => ⟨(z.ok.1.2.2.1 l m).1.trans (by omega), (z.ok.1.2.2.1 l m).2⟩,
                Nat.succ_le_succ z.ok.1.2.2.2⟩, z.ok.2⟩
        · exact fun _ => wPure Ev.want
      intro u
      apply wOnce (r' := spot) (x := atOf x.1 before.a now.a) (fun a => (turned x.1 (turns x.1 before.a now.a) a (liveOf x.1 a now.a)
        (takenOf x.1.task x.2.2.1.list (liveOf x.1 a now.a)) (picksOf a now.a)).put x.2.1 (x.1.deposits said.a))
      · beta_reduce; unfold atOf; exact (inferInstance : Ev E _ (before.a.1.length < now.a.1.length) _ _ _).branch (fun _ => test_zero)
          (fun g => by rw [if_pos g]; exact evInr Ev.want) fun g => by rw [if_neg g]; exact Ev.want
      intro a ea
      apply wOnce (x := liveOf x.1 a.a now.a) (fun n => (turned x.1 (turns x.1 before.a now.a) a.a n (takenOf x.1.task x.2.2.1.list n)
        (picksOf a.a now.a)).put x.2.1 (x.1.deposits said.a))
        ((live_makes k).call (x := (x.1, a.a, now.a)) Ev.want)
      intro n _
      apply wOnce (x := takenOf x.1.task x.2.2.1.list n.a) (fun d => (turned x.1 (turns x.1 before.a now.a) a.a n.a d (picksOf a.a now.a)).put
        x.2.1 (x.1.deposits said.a))
        ((taken_makes k).call (x := (x.1.task, x.2.2.1.list, n.a)) (evSuch br Ev.want))
      intro d _
      have := (picks_makes k).call (E := E) (x := (a.a, now.a))
        (v := pair (pair (pair (pair (pair (pair (pair w before.w) said.w) now.w) u.w) a.w) n.w) d.w) Ev.want
      apply wFrom (r' := _root_.Cost.both (wl β) (_root_.Cost.both (sized β) Programs.said))
        (y := (turned x.1 (turns x.1 before.a now.a) a.a n.a d.a (picksOf a.a now.a), x.2.1, x.1.deposits said.a))
      · exact evBoth ((turned_makes k).call (x := (x.1, turns x.1 before.a now.a, a.a, n.a, d.a, picksOf a.a now.a))
          (evSuch (by rw [ea]; exact h.1.2.turn n0 _ _ _ _ _) Ev.want)) (evBoth Ev.want ((deposits_makes k).call (X := Link G × Response G) (x := (x.1, said.a)) Ev.want))
      · exact fun u g => (put_made k).spec E β π δ φ (j + 1) _ u g (by unfold turned; dsimp only; split_ifs <;> omega)
          (fun q => show a.a.isRight from by rw [ea]; unfold atOf; split_ifs; exacts [rfl, wv q]) l₀ e
    · generalize stepFee φ x.1 = q
      simp only [Nat.add_comm _ q, Nat.add_left_comm _ q, Nat.add_assoc q]
      exact Nat.add_le_add_left (paidShow E (by decide +kernel)) q
  · exact Sized.out.trans (by decide +kernel)
theorem mark_made : Made (2 ^ 10) fun g => ∀ (G : Setup) E β (m : Option Bytes) (r : Broadcast G) (y : Bytes) w, r.aux = y.map (·.val) →
    _root_.Cost.both (maybe noted') (common β) (m, r) w → Ev E w (MoulinHelped.marked m r) (common β) g (2 ^ 23) := by
  apply Exists.intro; refine ⟨fun G E β m r y w e h => ?_, ?_⟩
  · have R : Ev E w r (common β) .snd 1 := ⟨_, _, rfl, h.2, le_rfl⟩
    have M : Ev E w m (sized (2 ^ 21 + 16)) _ _ := Ev.within (Ev.encoded (⟨_, _, rfl, h.1, le_rfl⟩ : Ev E w m (maybe noted') .fst 1)) (by decide +kernel)
    have A : Ev E w (MoulinHelped.marked m r).aux (Programs.octets β) _ _ := (((inferInstance : Ev E w r.aux (Programs.octets β) _ _).comp (c' := .fst) (m' := 1) (e' := y)
      (r' := sized β) fun u ⟨y', p, e', g⟩ => ⟨_, _, rfl, by
        obtain ⟨rfl, -⟩ := Prod.mk.inj (auxOf_inj (p := none) (((List.append_nil _).trans e.symm).trans e')); exact g.1, le_rfl⟩).two M).as (by
      rintro _ ⟨a, b, rfl, ha, hb⟩
      exact ⟨y, m, by cases m <;> simp [MoulinHelped.marked, auxOf, e], ha, hb⟩)
    have same {γ : Type} (f : Broadcast G → γ) (u : ∀ p, f (MoulinHelped.marked (some p) r) = f r) : f (MoulinHelped.marked m r) = f r := by cases m; exacts [rfl, u _]
    exact (evCommonAt (r := MoulinHelped.marked m r) (evEq (same (·.sum) fun _ => rfl) inferInstance) (evEq (same (·.word) fun _ => rfl) inferInstance)
      (evEq (same (·.list) fun _ => rfl) inferInstance) (evEq (same (·.nonces) fun _ => rfl) inferInstance) (evEq (same (·.sid) fun _ => rfl) inferInstance)
      (evEq (same (·.audited) fun _ => rfl) inferInstance) (evEq (same (·.rows) fun _ => rfl) inferInstance) (evEq (same (·.request) fun _ => rfl) inferInstance)
      A (evEq (same (·.fast) fun _ => rfl) inferInstance)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem marked_list (m : Option Bytes) (r : Broadcast G) : (MoulinHelped.marked m r).list = r.list := by cases m <;> rfl
abbrev auditsCost : Poly := ⟨208 * 2 ^ 40, 10820, 0, 17120, 0, 1, 1283, 0⟩
theorem audits_made : Made (2 ^ 22 + 2 ^ 21 + 2 ^ 20) fun g => ∀ E β π [Lends E G k β π] δ φ j
    (x : Link G × ℕ × Cut G × Wires G × Bytes × Bytes × Finset (Party G) × Option Bytes) w,
    _root_.Cost.both (wl β) (_root_.Cost.both (sized β) (_root_.Cost.both cutRep (_root_.Cost.both (mated β) (_root_.Cost.both (sized β) (_root_.Cost.both dig (_root_.Cost.both seatSet (maybe noted'))))))) x w → x.1.n ≤ j + 18 → x.1.n ≠ 0 →
    Loose x.1.task x.2.2.1 → x.2.2.1.word.length ≤ 64 → Waved x.1 → ∀ l₀, core l₀ = core x.1 → Wt E δ β φ w (ready k β j x.2.1 l₀)
      (audits x.1.task x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2) out (wires k β (j + 1)) g
      (auditsCost.at β π φ + φ.show + oweFee φ x.1 + stepFee φ x.1) := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ j x w h n n0 lo wo wv l₀ e => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply wLe
    · unfold audits; apply wNext (r := stream)
      · apply wIte Ev.wantCode
        · intro _
          have : Ev E w x.2.2.1.word dig _ _ := evShort Ev.wantCode (by omega)
          exact wAsk (Ev.within Ev.wantCode ((bits₀ E (by decide +kernel))))
        · exact fun _ => wPure Ev.want
      intro a
      apply wOnce (fun r => (marked x.1 x.2.2.1 r).owing (MoulinHelped.marked x.2.2.2.2.2.2.2 r) >>= fun l' =>
          stepped l' x.2.1 (MoulinHelped.marked x.2.2.2.2.2.2.2 r) ⟨fun _ => none, l'.received x.2.2.1, x.2.2.2.2.2.2.1⟩)
        ((common_makes k).call (x := (x.1, x.2.2.1, x.2.2.2.1, a.a, x.2.2.2.2.1)) (evSuch lo Ev.want))
      intro r er
      have br : Brief r.a.list := by rw [er]; exact lo.brief _ _
      apply wOnce (x := marked x.1 x.2.2.1 r.a) (r' := wl β) (fun l => l.owing (MoulinHelped.marked x.2.2.2.2.2.2.2 r.a) >>= fun l' =>
          stepped l' x.2.1 (MoulinHelped.marked x.2.2.2.2.2.2.2 r.a) ⟨fun _ => none, l'.received x.2.2.1, x.2.2.2.2.2.2.1⟩)
      · have : Ev E (pair (pair w a.w) r.w) x.2.2.1.word dig _ _ := evShort Ev.wantCode (by omega)
        have : Ev E (pair (pair w a.w) r.w) (if x.1.n = 19 ∧ x.1.attempts = 0 ∧ ¬ x.1.task.attempts = 0 then decoded x.1.task r.a.list else x.1.masked) masking _ _ :=
          (Ev.wantCode (e := x.1.n = 19 ∧ x.1.attempts = 0 ∧ ¬ x.1.task.attempts = 0)).branch (fun _ => test_zero)
            (fun g => ((decoded_makes k).call (x := (x.1.task, r.a.list)) (evSuch br Ev.want)).as fun _ u => by rwa [if_pos g])
            fun g => (inferInstance : Ev E _ x.1.masked masking _ _).as fun _ u => by rwa [if_neg g]
        exact mkLink h.1.2
      intro l el
      apply wOnce (r' := common β) (x := MoulinHelped.marked x.2.2.2.2.2.2.2 r.a) (fun q => l.a.owing q >>= fun l' =>
          stepped l' x.2.1 q ⟨fun _ => none, l'.received x.2.2.1, x.2.2.2.2.2.2.1⟩)
        ((Ev.want (e := (x.2.2.2.2.2.2.2, r.a)) (r := _root_.Cost.both (maybe noted') (common β))).comp fun u => mark_made.spec G E β _ _ x.2.2.2.2.1 u (er ▸ rfl))
      intro q eq
      apply wNext (wFrom (y := (l.a, x.2.2.2.2.2.2.2, q.a)) (r' := _root_.Cost.both (wl β) (_root_.Cost.both (maybe noted') (common β))) Ev.want fun u g =>
        wLe ((owing_made k).spec E β π δ φ _ _ u x.2.2.2.2.1 g (by rw [eq, er]; cases x.2.2.2.2.2.2.2 <;> simp [MoulinHelped.marked, auxOf, Link.common]))
          (n' := (⟨5 * 2 ^ 40, 2 ^ 6, 0, 410, 0, 0, 1, 0⟩ : Poly).at β π φ + oweFee φ x.1) (by rw [el]; exact le_rfl))
      rintro ⟨l', u', g', a', b', c', e'⟩
      have : Has _ l' u' := ⟨g'⟩
      rw [el] at e'
      apply wFrom (y := (l', x.2.1, q.a, ⟨fun _ => none, l'.received x.2.2.1, x.2.2.2.2.2.2.1⟩))
        (r' := _root_.Cost.both (wl β) (_root_.Cost.both (sized β) (_root_.Cost.both (common β) (privAt l'))))
      · have lo' : Loose l'.task x.2.2.1 := by rw [e']; exact lo
        exact evBoth (Ev.want (e := l') (r := wl β)) (evBoth (Ev.want (e := x.2.1) (r := sized β)) (evBoth (Ev.want (e := q.a) (r := common β))
          ((priv_makes k).call (x := (l', x.2.2.1, x.2.2.2.2.2.2.1)) (evSuch lo' Ev.want))))
      · exact fun u g => wLe ((stepped_made k).spec E β π δ φ j _ u g (by rw [e']; exact n) (by rw [e']; exact n0) (by rw [eq, marked_list]; exact br)
          (by rw [e']; exact wv) l₀ (by rw [e']; exact e)) (n' := steppedCost.at β π φ + φ.show + stepFee φ x.1) (by rw [e']; exact le_rfl)
    · generalize stepFee φ x.1 = q, oweFee φ x.1 = p
      simp only [Nat.add_comm _ q, Nat.add_left_comm _ q, Nat.add_assoc q]
      refine Nat.add_le_add_left ?_ q
      simp only [Nat.add_comm _ p, Nat.add_left_comm _ p, Nat.add_assoc p]
      exact Nat.add_le_add_left (paidShow E (by decide +kernel)) p
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs.Wire
