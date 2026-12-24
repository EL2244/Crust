import Refine.RangeKeys.Proof.Game.Values
/-! # While links hold, steps are fair -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting} {T : Table Y.sam} {a : Rho × Mat} {k : Fin Y.n → Bytes × Y.SK} {grp : shape.Group}

variable {W : World (frame Y (groupOf a k))} {κ : Fin Y.U} {l : Fin Y.n} {m : Model Y} {s : State Y} {R : Fresh Y}

theorem b0_eq (g : Group) (sh : Shape) : bodyAt g sh 0 = g.headerLen + 7219 + 64 * sh.lots g := by
  simp [bodyAt, cmsAt, Shape.bodyAt, Shape.keyLots]
/-- The stream that a receiver reads. -/
theorem receiver_stream (O : Oracles) (links : ℕ → Option Link) {sid : Bytes} (hs : sid.length = 64) {i : ℕ} (hi : i < 256) (j : ℕ)
    (secret : Bytes) (n : ℕ) : stream (receiverOf O links) sid i j secret n = match links i with
      | some e => if sid = e.sid ∧ secret = e.secret then (List.range n).map (e.stream[·]!) else stream O sid i j secret n
      | none => stream O sid i j secret n := by
  have e : (sid ++ le 1 i ++ le 1 j ++ secret)[64]!.val = i := by
    rw [append_get!, if_pos (by simp [hs]), append_get!, if_pos (by simp [hs]), append_get!, if_neg (by simp [hs])]
    simp [hs, le]; omega
  have t : (sid ++ le 1 i ++ le 1 j ++ secret).take 64 = sid := by simp only [List.append_assoc]; exact List.take_left' hs
  have d : (sid ++ le 1 i ++ le 1 j ++ secret).drop 66 = secret := List.drop_left' (by simp [hs])
  simp only [stream, vals, receiverOf, guarded, e, t, d, true_and]
  cases links i with
  | none => rfl
  | some e => rw [Option.bind_some]; dsimp only; split <;> rfl
/-- An authentic dealing of an honest dealer is good, with the points and digests of the model. -/
theorem genuine_verdict (h : Ready T a k grp) {x : Dealt} {req : Slice U8} (hs : x.session.sid.length = 64)
    (plays : Plays W κ l m (.dealt x)) (noted : ∀ j ∉ Y.C, ∃ y, Noted W κ j m (s.notes κ j) y)
    (len : x.place (groupOf a k) (bytes req.val) ((groupOf a k).n + 1) = (bytes req.val).length) :
    let O := oraclesFor T a k s κ l R (.dealt x) (.check req)
    Genuine O (groupOf a k) (s.notes κ) l (.dealt x) (.check req) → ∀ i ∉ Y.C,
    x.verdicts O (groupOf a k) (bytes req.val) (i.val + 1) = .missing ∨ m.1.dealt κ i ∧ ∃ key hd,
      x.verdicts O (groupOf a k) (bytes req.val) (i.val + 1) = .good (holding W.T κ i l) key
        (joinDigs fun b => (W.T (.g (κ, i, b) (coins W.T (κ, i, b)).op) : Dig × Cover Y.G).1) hd := by
  intro O gen i hi
  refine or_iff_not_imp_left.2 fun ne => ?_
  obtain ⟨e, he, e1, e2, e3⟩ := gen i hi ne
  obtain ⟨y, nt⟩ := noted i hi
  obtain ⟨dl, ok, sl⟩ := nt.links l e he
  have n := h.ok.size
  have p : Plain Y a O := plain_for s κ l R _ _
  have fl : x.Flags (bytes req.val) (i.val + 1) := not_not.1 fun c => ne (if_neg c)
  have pl := place_le (g := groupOf a k) (Nat.succ_pos _) i.isLt fl
  simp only [shownIn, plays.1.1, plays.1.2] at e2 e3 pl
  obtain ⟨c1, c2⟩ := ok (by rw [← e2, cut_length]; exact min_eq_left (Nat.le_sub_of_add_le' (len ▸ pl)))
  have st : stream O e.sid (i.val + 1) (l.val + 1) e.secret ((shapeOf Y.sh).values (groupOf a k)) = e.stream := by
    have := i.isLt
    simp only [O, oraclesFor]
    rw [receiver_stream _ _ (e1 ▸ hs) (by omega), dif_pos (show i.val + 1 - 1 < Y.n from i.isLt),
      show (s.notes κ ⟨i.val + 1 - 1, _⟩).links (l.val + 1) = some e from he]
    simp only [and_self, if_true, ← sl]
    exact (map_eq_range _ id).symm.trans (List.map_id _)
  have rc := c2 O p st
  refine ⟨dl, ?_⟩
  simp only [Dealt.verdicts, if_pos fl, Dealt.verdict, plays.1.1, plays.1.2, e2, Nat.add_sub_cancel, Nat.add_sub_cancel_left] at ne ⊢
  rw [b0_eq] at e3 rc
  rw [e2] at e3
  split_ifs at ne ⊢
  · rw [e3, e1, rc]; exact ⟨_, _, congrArg (Verdict.good _ _ · _) c1⟩
  · exact absurd rfl ne

theorem hashed_sub (t : Notes) (O g seed lasting st x c y r) : t.hashed ⊆ (t.after O g seed lasting st x c y r).hashed := by
  unfold Notes.after
  split <;> first | exact List.subset_append_right .. | exact List.Subset.refl _ | skip
  dsimp only; split
  · exact List.subset_append_right ..
  · exact List.Subset.refl _
/-- The premises on tags and on the digests of a nonce's lots. -/
theorem fair_of (h : Ready T a k grp) (hW : W.T = T) (hl : l ∉ Y.C) {x : Local} {c : Ask} {pub y r}
    (hs : ∀ z, x = .joined z → z.sid.length = 64) (hd : ∀ z, x = .dealt z → z.session.sid.length = 64)
    (plays : Plays W κ l m x) (noted : ∀ j ∉ Y.C, ∃ y, Noted W κ j m (s.notes κ j) y)
    (own : Stored (g := groupOf a k) κ l m (s.notes κ l).hashed x) (apart : Apart (s.notes κ)) :
    let O := oraclesFor T a k s κ l R x c; let g := groupOf a k
    Genuine O g (s.notes κ) l x c →
    Apart (update (s.notes κ) l ((s.notes κ l).after O g (.ofFn R.1) (bytes (Y.lasting l).val) (streamsOf T a κ l R) x c y r)) →
    Fair W κ l m O x (c.call R l pub) := by
  intro O g gen far
  have hear : ∀ {k d tags} {P : Fin Y.n → Prop}, (∀ j ∉ Y.C, k.Counts O d tags j.val → d ∈ (s.notes κ j).echoed) →
      (∀ j, Far Y (s.notes κ l).hashed (s.notes κ j).hashed → Means (g := g) κ j m (s.notes κ j).hashed d → P j) →
      Heard (F := frame Y g) O k d tags P := fun a b j hj c =>
    b j (apart l j) ((noted j hj).choose_spec.echoed _ (a j hj c))
  have req : ∀ {z : Signer} {r tags}, x = .signer z → (∀ j ∉ Y.C, z.session.links.Counts O z.nonces[number (r.take 4)]!.request tags j.val →
      z.nonces[number (r.take 4)]!.request ∈ (s.notes κ j).echoed) → HeardRequest (F := frame Y g) κ l m O z r tags :=
    fun e a π hπ r hr => by subst e; exact hear a fun j f b => b.request f ((own π hπ).2.2 _ r hr)
  cases x <;> cases c <;> try trivial
  · exact fun P hP d hd' => (dealtBy_for h W hW s κ l R _ (hs _ rfl) plays.1 plays.2.1 (by simpa [Except.toOption] using
      (show _ from by cases e : Joined.admit O g _ _ <;> rw [e] at hP <;> cases hP; rfl)) (by
      cases e : dealing O g _ _ _ _ _ _ _ <;> rw [e] at hd' <;> cases hd'; rfl)).1
  · intro len i hi v key cm hd' e
    rcases genuine_verdict h (hd _ rfl) plays noted len gen i hi with e' | ⟨dl, _, _, e'⟩ <;> rw [e'] at e <;> cases e
    exact ⟨dl, rfl, rfl⟩
  · obtain ⟨d, ⟨-, -, -, -, e⟩, -⟩ := plays
    exact hear gen fun j f b => (b.deal f (own d e)).trans e.symm
  · obtain ⟨π, e, -⟩ := plays
    exact hear gen fun j f b => (b.plan f (own π e)).trans (Eq.symm e)
  · exact req rfl gen
  · refine ⟨req rfl gen, fun π hπ hv e => ?_⟩
    have p : Plain Y a (based Y a) := plain_based
    have := far l l
    simp only [update_self] at this
    exact congrArg Prod.snd (this (_, _) (List.mem_cons_self ..) (_, _) (List.mem_cons_of_mem _ ((own π hπ).2.1 _ hv))
      (by rw [← p.dig_fixed "range-keys/group"]; exact e))

end Refine.RangeKeys.Code
