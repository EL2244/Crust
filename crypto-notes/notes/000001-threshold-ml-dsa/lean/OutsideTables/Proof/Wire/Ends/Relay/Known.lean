import OutsideTables.Proof.Wire.Ends.Relay.Book

/-! # The records of the functionality, against what the board has settled and released -/
noncomputable section
namespace OutsideTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position Fp statistic)
variable {p : Profile} (Cs : Finset p.Holder) (key : Key)

/-- The true number at a position. -/
def numberOf (I : MoulinTables.Vault p.helpers) (l : Listing p) (i : ℕ) (π : Pick) : Fp :=
  statistic key.2 (I.nonces (l.at i).attempt) π.chal + (I.kits (l.at i).kit).mask
structure Known (B : Book p) (I : MoulinTables.Vault p.helpers) (T : Listing p → Option (Seeds p)) (L : Set (Listing p × ℕ × Bool)) : Prop where
  recs : ∀ n r, B.records n = some r → r.list.coin = n ∧ (∃ j, .list r.list ∈ B.called j) ∧ B.Agreed Cs r.list (.list r.list) ∧
    T r.list = if r.named then some r.seeds else none
  settled : ∀ l e, T l = some e → ∃ r, B.records l.coin = some r ∧ r.list = l
  seeds : ∀ j n o, B.lists j n = some o → o.seeds ≠ none → ∃ r, B.records n = some r ∧ r.list = o.list
  masked : ∀ j l i π, .mask l i π ∈ B.called j → ∃ r, B.records l.coin = some r ∧ r.list = l
  masks : ∀ n r i, B.records n = some r → (∀ y, r.masks i = some y → y.2 = numberOf key I r.list i y.1 ∧ B.Agreed Cs r.list (.mask r.list i y.1)) ∧
    ∀ π, B.Agreed Cs r.list (.mask r.list i π) → ∃ d, r.masks i = some (π, d)
  verdicts : ∀ n r i, B.records n = some r → (∀ b, r.verdicts i = some b ↔ (r.list, i, b) ∈ L) ∧
    (r.verdicts i ≠ none → ∃ y, r.masks i = some y ∧ B.Agreed Cs r.list (.answer r.list i y.1 y.2))
  released : ∀ l i b, (l, i, b) ∈ L → ∃ r, B.records l.coin = some r ∧ r.list = l
variable {Cs key} {B B' : Book p} {I I' : MoulinTables.Vault p.helpers} {T : Listing p → Option (Seeds p)} {L : Set (Listing p × ℕ × Bool)}
theorem Known.first : Known Cs key ({} : Book p) I (fun _ => none) ∅ := by constructor <;> simp
/-- A complete list has an honest signer. -/
theorem Known.signer (k : Known Cs key B I T L) (h : B.Local Cs) {n r} (e : B.records n = some r) : ∃ j ∈ r.list.signers \ Cs, .list r.list ∈ B.called j := by
  obtain ⟨-, ⟨j, a⟩, -⟩ := k.recs n r e; exact ⟨j, (h.listed j _ a).signs.1, a⟩
/-- A move that keeps the records. -/
theorem Known.quiet (k : Known Cs key B I T L) (e : B'.records = B.records) (up : ∀ j v, v ∈ B.called j → v ∈ B'.called j)
    (sd : ∀ j n o, B'.lists j n = some o → o.seeds ≠ none → ∃ r, B.records n = some r ∧ r.list = o.list)
    (mk : ∀ j l i π, .mask l i π ∈ B'.called j → .mask l i π ∈ B.called j ∨ ∃ r, B.records l.coin = some r ∧ r.list = l ∧ ¬ B'.Agreed Cs l (.mask l i π))
    (same : ∀ n r i π, B.records n = some r → B.Agreed Cs r.list (.mask r.list i π) → numberOf key I' r.list i π = numberOf key I r.list i π) :
    Known Cs key B' I' T L := by
  have ag {l v} (a : B.Agreed Cs l v) : B'.Agreed Cs l v := fun j m => up j v (a j m)
  refine ⟨fun n r a => ?_, e ▸ k.settled, e ▸ sd, fun j l i π a => ?_, fun n r i a => ⟨fun y b => ?_, fun π b => ?_⟩, fun n r i a => ?_, e ▸ k.released⟩
  · obtain ⟨a, ⟨j, b⟩, c, d⟩ := k.recs n r (e ▸ a); exact ⟨a, ⟨j, up _ _ b⟩, ag c, d⟩
  · rw [e]; exact (mk j l i π a).elim (k.masked j l i π) fun ⟨r, b, c, _⟩ => ⟨r, b, c⟩
  · obtain ⟨c, d⟩ := (k.masks n r i (e ▸ a)).1 y b; exact ⟨c.trans (same n r i _ (e ▸ a) d).symm, ag d⟩
  · exact (k.masks n r i (e ▸ a)).2 π fun j m => (mk j _ i π (b j m)).resolve_right fun ⟨_, _, _, c⟩ => c b
  · obtain ⟨c, d⟩ := k.verdicts n r i (e ▸ a); exact ⟨c, fun u => (d u).imp fun y w => ⟨w.1, ag w.2⟩⟩
/-- No list on the coin is complete before its last signer lists. -/
theorem Known.unset (k : Known Cs key B I T L) (h : B.Local Cs) {j l} (t : B.Lists j l) : B.records l.coin = none := by
  by_contra u
  obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 u
  obtain ⟨a, ⟨i, b⟩, c, -⟩ := k.recs _ r e
  have held := h.marks j (.coin l.coin) (by rw [t.coin]; nofun)
  exact h.fresh t (c j ((h.listed i _ b).common held (.inr (by rw [a])))) a
theorem Known.complete (k : Known Cs key B I T L) (h : B.Local Cs) {j l e} {named : Prop} (t : B.Lists j l) (a : (B.listed j l).Agreed Cs l (.list l)) :
    Known Cs key (B.completed j l e named) I (if named then update T l (some e) else T) L := by
  have no := k.unset h t
  have mem : j ∈ l.signers \ Cs := ((h.marks j (.coin l.coin) (by rw [t.coin]; nofun)).signs (h.joins t)).1
  have rc (n) : (B.completed j l e named).records n = if n = l.coin then some { list := l, seeds := e, named := named } else B.records n := note_records
  have cl {i v} : v ∈ (B.completed j l e named).called i ↔ (i = j ∧ v = .list l) ∨ v ∈ B.called i := listed_called
  have old {n r} (u : B.records n = some r) : n ≠ l.coin ∧ r.list ≠ l := ⟨fun w => by simp [w, no] at u, fun w => by
    have := (k.recs n r u).1; rw [w] at this; simp [← this, no] at u⟩
  have keep {l'} (u : ∃ r, B.records l'.coin = some r ∧ r.list = l') : ∃ r, (B.completed j l e named).records l'.coin = some r ∧ r.list = l' :=
    u.imp fun r w => ⟨by rw [rc, if_neg (old w.1).1, w.1], w.2⟩
  have ag {l' v} (w : ∀ l, v ≠ .list l) : (B.completed j l e named).Agreed Cs l' v ↔ B.Agreed Cs l' v :=
    forall₂_congr fun i _ => by simp [cl, w l]
  have T' {l'} (u : l' ≠ l) : (if named then update T l (some e) else T) l' = T l' := by split_ifs <;> simp [u]
  have Tl : T l = none := by
    by_contra u; obtain ⟨c, w⟩ := Option.ne_none_iff_exists'.1 u
    obtain ⟨r, w, -⟩ := k.settled l c w; simp [no] at w
  refine ⟨fun n r u => ?_, fun l' c u => ?_, fun i n o u w => ?_, fun i l' x π u => keep (k.masked i l' x π (by simpa [cl] using u)),
    fun n r i u => ?_, fun n r i u => ?_, fun l' i b u => keep (k.released l' i b u)⟩
  · rw [rc] at u; split_ifs at u with w
    · cases u; exact ⟨w.symm, ⟨j, cl.2 (.inl ⟨rfl, rfl⟩)⟩, a, by dsimp only; split_ifs <;> simp [Tl]⟩
    · obtain ⟨b, ⟨i, c⟩, d, f⟩ := k.recs n r u
      exact ⟨b, ⟨i, cl.2 (.inr c)⟩, fun i m => cl.2 (.inr (d i m)), (T' (old u).2).trans f⟩
  · by_cases w : l' = l
    · exact ⟨_, by rw [rc, if_pos (by rw [w])], w.symm⟩
    · exact keep (k.settled l' c (T' w ▸ u))
  · rw [show (B.completed j l e named).lists i n = _ from listed_lists] at u
    split_ifs at u with x
    · cases u; exact (w rfl).elim
    · obtain ⟨r, b, c⟩ := k.seeds i n o u w; exact ⟨r, by rw [rc, if_neg (old b).1, b], c⟩
  · rw [rc] at u; split_ifs at u with w
    · cases u
      exact ⟨nofun, fun π b => (h.fresh t (h.masked j l i π ((ag fun _ e => by cases e).1 b j mem)).1 rfl).elim⟩
    · exact ⟨fun y z => ((k.masks n r i u).1 y z).imp id (ag fun _ e => by cases e).2, fun π z => (k.masks n r i u).2 π ((ag fun _ e => by cases e).1 z)⟩
  · rw [rc] at u; split_ifs at u with w
    · cases u
      exact ⟨fun b => ⟨nofun, fun x => by obtain ⟨r, y, -⟩ := k.released l i b x; simp [no] at y⟩, fun x => (x rfl).elim⟩
    · exact ⟨(k.verdicts n r i u).1, fun z => ((k.verdicts n r i u).2 z).imp fun y x => ⟨x.1, (ag fun _ e => by cases e).2 x.2⟩⟩
theorem Known.masking (k : Known Cs key B I T L) (h : B.Local Cs) {j n o π r} (ho : B.lists j n = some o) (hs : o.seeds ≠ none) (hr : B.records n = some r)
    (a : (B.masked j n o π).Agreed Cs o.list (.mask o.list o.picks.length π)) : r.list = o.list ∧ Known Cs key
    ((B.masked j n o π).note n { r with masks := update r.masks o.picks.length (some (π, numberOf key I o.list o.picks.length π)) }) I T L := by
  obtain ⟨r', b, rl⟩ := k.seeds j n o ho hs
  obtain rfl : r = r' := Option.some.inj (hr.symm.trans b)
  have op := h.opened j n o ho
  have mem := (h.listed j _ op.called).signs.1
  have not (π') : ¬ B.Agreed Cs o.list (.mask o.list o.picks.length π') := fun u => by simpa using (op.masks _ _).1 (u j mem)
  generalize hB : (B.masked j n o π).note n _ = B'
  have rc (m) : B'.records m = if m = n then some { r with masks := update r.masks o.picks.length (some (π, numberOf key I o.list o.picks.length π)) }
      else B.records m := hB ▸ note_records
  have cl {i v} : v ∈ B'.called i ↔ (i = j ∧ v = .mask o.list o.picks.length π) ∨ v ∈ B.called i := hB ▸ masked_called
  have ls {i m} : B'.lists i m = if i = j ∧ m = n then some { o with picks := o.picks ++ [π] } else B.lists i m := hB ▸ masked_lists
  have up {l v} (u : B.Agreed Cs l v) : B'.Agreed Cs l v := fun i m => cl.2 (.inr (u i m))
  have down {l v} (u : B'.Agreed Cs l v) (w : v ≠ .mask o.list o.picks.length π) : B.Agreed Cs l v := fun i m => (cl.1 (u i m)).resolve_left fun x => w x.2
  have keep {m l'} (u : ∃ r, B.records m = some r ∧ r.list = l') : ∃ r, B'.records m = some r ∧ r.list = l' := by
    obtain ⟨s, u, w⟩ := u
    rw [rc]; split_ifs with x
    · subst x; exact ⟨_, rfl, by rw [← w, Option.some.inj (u.symm.trans hr)]⟩
    · exact ⟨s, u, w⟩
  refine ⟨rl, fun m s u => ?_, fun l c u => keep (k.settled l c u), fun i m s u w => ?_, fun i l x π' u => ?_, fun m s i u => ?_, fun m s i u => ?_,
    fun l i b u => keep (k.released l i b u)⟩
  · rw [rc] at u; split_ifs at u with w
    · cases u; obtain ⟨b, ⟨i, c⟩, d, f⟩ := k.recs n r hr; exact ⟨w ▸ b, ⟨i, cl.2 (.inr c)⟩, up d, f⟩
    · obtain ⟨b, ⟨i, c⟩, d, f⟩ := k.recs m s u; exact ⟨b, ⟨i, cl.2 (.inr c)⟩, up d, f⟩
  · rw [ls] at u; split_ifs at u with x
    · cases u; exact keep ⟨r, x.2 ▸ hr, rl⟩
    · exact keep (k.seeds i m s u w)
  · rcases cl.1 u with ⟨-, u⟩ | u
    · cases u; exact keep ⟨r, op.coin ▸ hr, rl⟩
    · exact keep (k.masked i l x π' u)
  · rw [rc] at u; split_ifs at u with w
    · cases u; dsimp only
      by_cases x : i = o.picks.length
      · subst x
        rw [update_self, rl]
        refine ⟨fun y z => by cases z; exact ⟨rfl, hB ▸ a⟩, fun π' z => ?_⟩
        by_cases y : π' = π
        exacts [⟨_, by rw [y]⟩, (not π' (down z (by simp [y]))).elim]
      · rw [update_of_ne x]
        exact ⟨fun y z => ((k.masks n r i hr).1 y z).imp id up, fun π' z => (k.masks n r i hr).2 π' (down z (by simp [x]))⟩
    · refine ⟨fun y z => ((k.masks m s i u).1 y z).imp id up, fun π' z => (k.masks m s i u).2 π' (down z fun y => w ?_)⟩
      rw [← (k.recs m s u).1, (View.mask.inj y).1, op.coin]
  · rw [rc] at u; split_ifs at u with w
    · cases u; dsimp only
      refine ⟨(k.verdicts n r i hr).1, fun z => ?_⟩
      obtain ⟨y, c, d⟩ := (k.verdicts n r i hr).2 z
      have : i ≠ o.picks.length := fun x => not y.1 (by have := ((k.masks n r i hr).1 y c).2; rwa [rl, x] at this)
      exact ⟨y, by rw [update_of_ne this, c], up d⟩
    · exact ⟨(k.verdicts m s i u).1, fun z => ((k.verdicts m s i u).2 z).imp fun y x => ⟨x.1, up x.2⟩⟩
theorem Known.asking (k : Known Cs key B I T L) {n r i y} (b : Bool) (hr : B.records n = some r) (hy : r.masks i = some y) (hv : r.verdicts i = none)
    (a : B.Agreed Cs r.list (.answer r.list i y.1 y.2)) :
    Known Cs key (B.note n { r with verdicts := update r.verdicts i (some b) }) I T (insert (r.list, i, b) L) := by
  have keep {m l'} (u : ∃ r, B.records m = some r ∧ r.list = l') :
      ∃ s, (B.note n { r with verdicts := update r.verdicts i (some b) }).records m = some s ∧ s.list = l' := by
    obtain ⟨s, u, w⟩ := u
    rw [note_records]; split_ifs with x
    · subst x; exact ⟨_, rfl, by rw [← w, Option.some.inj (u.symm.trans hr)]⟩
    · exact ⟨s, u, w⟩
  refine ⟨fun m s u => ?_, fun l c u => keep (k.settled l c u), fun j m s u w => keep (k.seeds j m s u w), fun j l x π u => keep (k.masked j l x π u),
    fun m s x u => ?_, fun m s x u => ?_, fun l x c u => ?_⟩
  · rw [note_records] at u; split_ifs at u with w
    · cases u; exact w ▸ k.recs n r hr
    · exact k.recs m s u
  · rw [note_records] at u; split_ifs at u with w
    · cases u; exact k.masks n r x hr
    · exact k.masks m s x u
  · rw [note_records] at u; split_ifs at u with w
    · cases u; dsimp only
      by_cases z : x = i
      · subst z
        refine ⟨fun c => ?_, fun _ => ⟨y, hy, a⟩⟩
        simp [← (k.verdicts n r x hr).1, hv, eq_comm]
      · rw [update_of_ne z]; exact ⟨fun c => by simp [← (k.verdicts n r x hr).1, z], (k.verdicts n r x hr).2⟩
    · have : s.list ≠ r.list := fun z => w (by rw [← (k.recs m s u).1, z, (k.recs n r hr).1])
      exact ⟨fun c => by simp [← (k.verdicts m s x u).1, this], (k.verdicts m s x u).2⟩
  · rcases u with u | u
    · cases u; exact keep ⟨r, (k.recs n r hr).1 ▸ hr, rfl⟩
    · exact keep (k.released l x c u)

/-- The reply shows a value of a complete step. -/
def Loud : (x : Call p) → x.Reply → Prop | .list .., some (some _) | .mask .., some (some _) | .ask .., some _ => True | _, _ => False
variable {H : Bytes → Out} {C : Finset p.Helper} {cap : ℕ}
/-- A call on the ideal steps that shows no such value keeps what is known. -/
theorem Known.goes {V V' : Vault p} {ans x r} (k : Known Cs key B V.items T L) (h : B.Local Cs) (fair : Fair key ans)
    (made : ∀ j l, .list l ∈ B.called j → ∀ y ∈ l.items, y ∈ B.made) (e : Goes H key C Cs cap ans (B.Lets x) B V x r B' V') (q : ¬ Loud x r) :
    B'.records = B.records ∧ Known Cs key B' V'.items T L := by
  have st := (h.next e.next).1
  have at' {n r i π} (a : B.records n = some r) (b : B.Agreed Cs r.list (.mask r.list i π)) :
      .attempt (r.list.at i).attempt ∈ B.made ∧ .kit (r.list.at i).kit ∈ B.made := by
    obtain ⟨j, c, d⟩ := k.signer h a
    have lt := (h.masked j _ i π (b j c)).2.1
    exact ⟨made j _ d _ (Listing.at_attempt lt).mem, made j _ d _ (Listing.at_kit lt).mem⟩
  have plain {B' : Book p} {I} (a : B'.records = B.records) (b : B'.called = B.called)
      (c : ∀ j n o, B'.lists j n = some o → o.seeds ≠ none → ∃ r, B.records n = some r ∧ r.list = o.list) (d : I = V.items) :
      B'.records = B.records ∧ Known Cs key B' I T L := ⟨a, k.quiet a (fun _ _ u => b ▸ u) c (fun _ _ _ _ u => .inl (b ▸ u)) fun _ _ _ _ _ _ => by rw [d]⟩
  have left {j n keep} : ∀ i m o, (B.leave j n keep).lists i m = some o → o.seeds ≠ none → ∃ r, B.records m = some r ∧ r.list = o.list := fun i m o a => by
    rw [leave_lists] at a; split_ifs at a; exact k.seeds i m o a
  have put {j n o o'} (ho : B.lists j n = some o) {X : Book p} (c : ∀ i m, X.lists i m = if i = j ∧ m = n then some o' else B.lists i m)
      (a : o'.list = o.list) (b : o'.seeds ≠ none → ∃ r, B.records n = some r ∧ r.list = o.list) :
      ∀ i m s, X.lists i m = some s → s.seeds ≠ none → ∃ r, B.records m = some r ∧ r.list = s.list := fun i m s u w => by
    rw [c] at u; split_ifs at u with z
    · cases u; rw [z.2, a]; exact b w
    · exact k.seeds i m s u w
  have gr {V' : Vault p} (a : Grown V V') : V'.items = V.items := by rw [a.1]
  cases e with
  | complete | masks | ask => exact (q trivial).elim
  | nonce _ a => exact ⟨rfl, k.quiet rfl (fun _ _ u => u) k.seeds (fun _ _ _ _ u => .inl u) fun n r i π b c => by
      simp only [numberOf]; rw [update_of_ne (by rintro rfl; exact a (at' b c).1)]⟩
  | kit _ a => exact ⟨rfl, k.quiet rfl (fun _ _ u => u) k.seeds (fun _ _ _ _ u => .inl u) fun n r i π b c => by
      simp only [numberOf]; rw [update_of_ne (by rintro rfl; exact a (at' b c).2)]⟩
  | commit _ _ _ _ _ a => exact plain rfl rfl k.seeds (fair.still _ _ (by simp [Stays]) _ a).1
  | plus _ a => exact plain rfl rfl k.seeds (gr a)
  | failed _ a => exact plain rfl rfl left (gr a)
  | close | spendIn | free => exact plain rfl rfl left rfl
  | @restart j => exact plain rfl rfl (fun i m o a => by
      by_cases u : i = j
      · subst u; simp [restarted] at a
      · exact k.seeds i m o (by simpa [restarted, u, setMarks] using a)) rfl
  | seeds a _ b =>
    obtain ⟨r, c, o, d, e, -⟩ := b
    exact plain rfl rfl (put a (fun _ _ => put_lists) rfl fun _ => ⟨r, c, by rw [e, Option.some.inj (a.symm.trans d)]⟩) rfl
  | told a | refuse a => exact plain rfl rfl (put a (fun _ _ => put_lists) rfl (by have := k.seeds _ _ _ a; exact this)) rfl
  | list _ a => exact ⟨rfl, k.quiet rfl st.called (fun i m o u w => by
      rw [listed_lists] at u; split_ifs at u
      · cases u; exact (w rfl).elim
      · exact k.seeds i m o u w) (fun _ _ _ _ u => .inl (by simpa [listed_called] using u)) fun _ _ _ _ _ _ => rfl⟩
  | answer a => exact ⟨rfl, k.quiet rfl st.called (put a (fun _ _ => answered_lists) rfl (by have := k.seeds _ _ _ a; exact this))
      (fun _ _ _ _ u => .inl (by simpa [answered_called] using u)) fun _ _ _ _ _ _ => rfl⟩
  | mask a b _ c _ _ d =>
    obtain ⟨r, u, w⟩ := k.seeds _ _ _ a (by simp [b])
    refine ⟨rfl, k.quiet rfl st.called (put a (fun _ _ => masked_lists) rfl (by have := k.seeds _ _ _ a; exact this)) (fun i l x π z => ?_) fun _ _ _ _ _ _ => by rw [gr c]⟩
    rcases masked_called.1 z with ⟨-, z⟩ | z
    · cases z; exact .inr ⟨r, (h.opened _ _ _ a).coin ▸ u, w, d.resolve_left (by simp [u])⟩
    · exact .inl z
  | _ => exact plain rfl rfl k.seeds rfl

end OutsideTables.Wire.Ends
