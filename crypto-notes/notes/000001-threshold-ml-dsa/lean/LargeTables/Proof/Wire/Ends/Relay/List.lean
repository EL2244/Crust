import LargeTables.Proof.Wire.Ends.Relay.Number

/-! # List on both sides -/
noncomputable section
namespace LargeTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Shares)
open LargeTables.Wire.Ends.Laws (Listable afterList law_list step_none)
open LargeTables.Signer.Using (baseOf listed listed_called Lists exists_common)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key}
  {s : State R} {B : Rec R} {N : Mem R} {M : Notes R} {ρ : Name → Option (Record p)} {S : Side R} {T : Cells R} {T' : Tbl R}

theorem quiet_list {K : Book p} {j l} (hk : K.key ≠ none) (u : Listable K j l) : quiet (Book.step C Q (.list j l) K) = some (afterList C K j l default) := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hk
  simp only [Book.step, hk, act, afterList]
  erw [if_pos u]
  by_cases w : (listed K j l).Agreed C (baseOf l)
  · rw [if_pos w]; erw [if_pos w]; rfl
  · rw [if_neg w]; erw [if_neg w]; rfl

variable (F : Fine (R := R) C C') (i : Inv g C C' key s B) (t : Tied C s B N M ρ) (e : Same T T')
include F i t e
theorem turn_list (j l) : Turns g C C' Q ν key (.move (.late (.list j l))) s B N M ρ S T T' := by
  change Coupled (Pairs C) 1 0 _ _
  obtain ⟨ρ₀, U₀, d⟩ := t.desk
  have bk : M.desk.book = swap s.desk.book ρ₀ := by rw [d]
  simp only [outerTurn, outerMove, Notes.turn, Notes.move]
  rw [lawWith_sample_seq, lawWith_seq (above g C Q ν key), booked]
  erw [above_call]
  by_cases hk : s.desk.book.key = none
  · rw [step_none hk (by simp), step_none (B := swap s.desk.book ρ) hk (by simp)]
    simp only [lawWith_pure, PMF.pure_map, PMF.pure_bind]
    exact .pure ⟨rfl, e, rfl, ρ, rfl, t⟩
  rw [law_list (h := half g) (κ := default) hk rfl, law_list (h := sampledBy g ν key) (B := swap s.desk.book ρ) (t := vaultOf s) (κ := s.vault.coins l.coin) hk rfl]
  simp only [PMF.pure_map, PMF.pure_bind, show Listable (swap s.desk.book ρ) j l = Listable s.desk.book j l from rfl]
  by_cases u : Listable s.desk.book j l
  swap
  · simp only [if_neg u]; exact .pure ⟨rfl, e, rfl, ρ, rfl, t⟩
  have ls : Lists s.desk.book j l := ⟨⟨u.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1⟩, u.2.1, u.2.2.2.2.2.1⟩
  have al : B.Allows C (.send j (.list l) (s.listJob key l) []) := (Always.list_ok i ls ρ []).1
  have mj : j ∈ l.signers \ C := mem_sdiff.2 ⟨u.2.1, al.1⟩
  have last : B.Last C (.list l) l.signers j ↔ (listed s.desk.book j l).Agreed C (baseOf l) := by
    refine ⟨fun x k hk => (listed_called ..).2 ?_, fun x k hk => ?_⟩
    · by_cases y : k = j
      exacts [.inl ⟨y, rfl⟩, .inr ((i.2.lists k _).1 (x (mem_erase.2 ⟨y, hk⟩)))]
    · exact (i.2.lists k _).2 (((listed_called ..).1 (x k (mem_of_mem_erase hk))).resolve_left fun y => ne_of_mem_erase hk y.1)
  have cp : M.copy C Q (.list j l) = M.onBook (afterList C (swap s.desk.book ρ₀) j l default).2 :=
    copy_eq (by rw [bk]; exact quiet_list (K := swap s.desk.book ρ₀) hk u)
  have rd (K : Book p) (h : K.key = s.desk.book.key) (τ) : Reads (s.listJob key l) { M.onBook K with toss := τ } (· ∈ l.all) :=
    ⟨by simp only [State.listJob, Notes.onBook, Desk.matrix, h], fun c => by simp only [State.listJob, Notes.onBook, d]⟩
  have ag (ρ') : (listed (swap s.desk.book ρ') j l).Agreed C (baseOf l) ↔ (listed s.desk.book j l).Agreed C (baseOf l) := Iff.rfl
  simp only [if_pos u, afterList]
  rw [afterList] at cp
  by_cases w : (listed s.desk.book j l).Agreed C (baseOf l)
  · have new : ρ l.coin = none := by
      by_contra z
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 z
      obtain ⟨J, k⟩ := t.recs.known _ r hr
      obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 k.done.2
      obtain ⟨x, x₁, x₂, x₃⟩ := exists_common F.ok ((card_le_card F.sub).trans F.card.le) (i.1.loc.called q _ ((i.2.lists q _).1 hq)).2.2.1 ls.valid
      have cx := (i.2.lists x _).1 (k.done.1 (mem_sdiff.2 ⟨x₁, x₃⟩))
      by_cases y : x = j
      · exact i.1.loc.fresh ls (y ▸ cx) k.coin
      · have rl : r.list = l := i.1.loc.once x _ cx _ ((i.2.lists x l).1 (last.2 w (mem_erase.2 ⟨y, mem_sdiff.2 ⟨x₂, x₃⟩⟩))) k.coin
        exact al.2.1 (rl ▸ k.done.1 (show j ∈ r.list.signers \ C from rl ▸ mj))
    have rc := t.recs.completes al (last.2 w) new fun v x => by
      have m : j ∈ v.list.signers \ C := x ▸ mj
      exact ⟨fun dn => i.1.loc.fresh ls ((i.2.numbers j v).1 (dn.1 m)).1 (by rw [x]), fun dn => i.1.loc.fresh ls ((i.2.releases j v).1 (dn.1 m)).1 (by rw [x])⟩
    rw [if_pos ((ag ρ₀).2 w)] at cp
    rw [if_pos w, if_pos ((ag ρ).2 w), cp]
    exact after_number (s := s.onDesk { s.desk with book := { (listed s.desk.book j l).note l.coin { list := l, toss := default } with signed := l.msg :: s.desk.book.signed } })
      e al (twin_list ⟨t.alike.who, t.alike.sent, t.alike.shut, t.alike.opened, t.alike.set⟩ (rd _ (by rfl) _) fun _ => rfl) ((Set.union_empty _).trans t.passed)
      ⟨_, U₀, by simp only [Notes.onBook, d]; rfl⟩ t.shared t.named t.sums rc
  · rw [if_neg (mt (ag ρ₀).1 w)] at cp
    rw [if_neg w, if_neg (mt (ag ρ).1 w), cp]
    exact after_number (s := s.onDesk { s.desk with book := listed s.desk.book j l }) (ρ := ρ)
      e al (twin_list ⟨t.alike.who, t.alike.sent, t.alike.shut, t.alike.opened, t.alike.set⟩ (rd _ (by rfl) _) fun x => (w (last.1 x)).elim) ((Set.union_empty _).trans t.passed)
      ⟨ρ₀, U₀, by simp only [Notes.onBook, d]; rfl⟩ t.shared t.named t.sums (by
        show Recs C _ (update M.toss l.coin (M.toss l.coin)) ρ
        rw [update_eq_self]; exact t.recs.waits al (mt last.1 w))

end LargeTables.Wire.Ends.Relay
