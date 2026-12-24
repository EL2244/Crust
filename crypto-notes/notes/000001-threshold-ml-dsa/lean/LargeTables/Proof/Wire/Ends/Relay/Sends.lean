import LargeTables.Proof.Signer.Fixed
import LargeTables.Proof.Wire.Ends.Relay.Calm
import LargeTables.Proof.Wire.Turns

/-! # Showings, Commit and List on both sides -/
noncomputable section
namespace LargeTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Shares)
open MoulinCores (Chal)
open LargeTables.Signer.Using (baseOf tossed listed Lists Valid)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key}
  {s : State R} {B : Rec R} {N : Mem R} {M : Notes R} {ρ : Name → Option (Record p)} {S : Side R} {T : Cells R} {T' : Tbl R}

/-- A message on both sides, from its twin. -/
theorem after_send {j l J chals P} {c' : Relay R (Option (Message R) × Notes R)} (e : Same T T') (al : B.Allows C (.send j l J chals))
    (tw : Twin C C' (Sent C B M j l J chals P) (lockSend C C' byTraces j l J chals B N) c') (ps : M.passed ∪ P = (B.sent C j l J chals).passed)
    (desk : ∃ ρ' U, M.desk = { s.desk with book := swap s.desk.book ρ', shifts := U }) (sh : M.shared = s.shared) (nm : M.named = s.named)
    (sums : ∀ a ∈ s.desk.book.committed, M.sums a = (s.commitJob (s.noise a) a).sums C a) (recs : Recs C (B.sent C j l J chals) M.toss ρ) :
    Coupled (Pairs C) 1 0 (lawWith (below C C') ((fun u => ((some ⟨l, u⟩ : Option (Message R)), s)) <$> post (.send j l J chals)) ((B, N), S, T))
      (lawWith (above g C Q ν key) c' (T', swap s.desk.book ρ, vaultOf s)) := by
  rw [lawWith_map, below_send N al, PMF.map_comp, ← PMF.map_id (lawWith (above g C Q ν key) c' _)]
  refine Coupled.map ((tw g Q ν key S T T' _ e).mono ?_ le_rfl le_rfl)
  rintro a ⟨b, U, _⟩ ⟨c, d, rfl⟩
  exact ⟨c.message.symm, d, rfl, ρ, rfl, c.alike, c.passed.trans ps, c.desk ▸ desk, c.shared.trans sh, c.named.trans nm, c.sums ▸ sums, c.toss ▸ recs⟩
theorem each_support {α : Type} {n : ℕ} {f : Fin n → PMF α} {y} (h : y ∈ (each n f).support) (i) : y i ∈ (f i).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨v, hv, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact Fin.cases ha (ih hv) i

variable (F : Fine (R := R) C C') (i : Inv g C C' key s B) (t : Tied C s B N M ρ) (e : Same T T')
include i t e
theorem turn_show (j n k c) : Turns g C C' Q ν key (.move (.show j n k c)) s B N M ρ S T T' := by
  change Coupled (Pairs C) 1 0 _ _
  obtain ⟨ρ', b⟩ := t.book
  simp only [outerTurn, outerMove, Notes.turn, Notes.move, show M.desk.shown j n k = s.desk.shown j n k by simp only [Desk.shown, b]; rfl]
  cases hv : s.desk.shown j n k with
  | none => exact stay t e _
  | some v =>
    have al := Always.show_ok i hv c
    obtain ⟨o, ho, hv⟩ := Option.bind_eq_some_iff.1 hv
    split_ifs at hv with lt
    cases hv
    obtain ⟨oc, oi, -⟩ := i.1.loc.opened j n o ho
    have len : k < 16 := by
      have f := (i.1.loc.form j _ oc).2.2 fun z => by simp [View.sent, z] at lt
      have := (i.1.loc.called j _ oc).2.2.1.2.2.1
      have : p.most ≤ 16 := by unfold Profile.most; split <;> omega
      omega
    have val : (Fin.ofNat 16 k).val = k := Nat.mod_eq_of_lt len
    simp only [Option.elim]
    rw [lawWith_map, lawWith_seq]
    erw [below_post]
    rw [leanO, board, if_pos al]
    erw [lawWith_map]
    rw [PMF.map_comp, PMF.map_comp, val]
    refine bind_rel (twin_show _ (home o.view k) k c g Q ν key S T T' _ e) ?_
    rintro ⟨r, S₁, T₁⟩ ⟨c', U, _⟩ ⟨d, e', rfl⟩
    simp only [comp_apply, t.passed, true_implies, show r ↔ c = c' from d]
    split_ifs with z
    swap
    · exact .pure ⟨rfl, e', rfl, ρ, rfl, t⟩
    obtain ⟨r, hr, rl⟩ := t.recs.complete _ (t.recs.passes _ _ z.2)
    obtain ⟨J, kn⟩ := t.recs.known _ r hr
    obtain ⟨k₀, hk⟩ := Option.ne_none_iff_exists'.1 (i.1.of_named (i.1.called_named oc _ List.mem_cons_self)).2.2
    have st : Book.step C Q (.reclaim j n k) (swap s.desk.book ρ) = pure ((), swap (s.desk.book.free j n k) ρ) := by
      simp only [Book.step, show (swap s.desk.book ρ).key = some k₀ from hk, act]
      rw [if_pos ⟨o, ho, lt, r, oi ▸ hr, rl, (kn.passed k).2 (rl ▸ z.2)⟩]; rfl
    rw [lawWith_map, above_pure st, PMF.pure_map, b]
    exact .pure ⟨rfl, e', rfl, ρ, rfl, t.move _ _ ρ' fun a ha => ⟨ha, rfl, rfl⟩⟩

include F in
theorem turn_commit (j a) : Turns g C C' Q ν key (.move (.commit j a)) s B N M ρ S T T' := by
  change Coupled (Pairs C) 1 0 _ _
  obtain ⟨ρ', U, d⟩ := t.desk
  have w : M.desk.Waits Q j a ↔ s.desk.Waits Q j a := by rw [d]; rfl
  simp only [outerTurn, outerMove, Notes.turn, Notes.move, w]
  split
  swap
  · exact stay t e _
  rename_i hw
  have nm := i.1.marks j (.attempt a) (by rw [hw.1]; nofun)
  obtain ⟨⟨m, seen⟩, hm⟩ := Option.ne_none_iff_exists'.1 nm
  obtain ⟨m₁, m₂, m₃, -⟩ := i.1.named _ m seen hm
  obtain ⟨u, hu, us, -⟩ := Sums.split_sums F.ok F.rings F.sub F.card m₁ m₂ m₃
  obtain ⟨k₀, hk⟩ := Option.ne_none_iff_exists'.1 (i.1.of_named nm).2.2
  obtain rfl := i.1.keyed k₀ hk
  have hk' : (swap s.desk.book ρ).key = some key.pub := hk
  have go (y : Name → p.Party → Pair) (hy : ∀ b ∈ s.desk.book.committed, y b = s.noise b) (x : Vec 5 Fq × Vec 6 Fq) (hx : x = (s.commitJob (y a) a).sums C a) :
      let s' : State R := { s with desk := s.desk.commits j a, noise := y }
      let M' : Notes R := { M with desk := M.desk.commits j a, sums := update M.sums a x }
      Coupled (Pairs C) 1 0 (lawWith (below C C') ((fun u => ((some ⟨.commit a, u⟩ : Option (Message R)), s')) <$>
        post (.send j (.commit a) (s.commitJob (y a) a) [])) ((B, N), S, T))
        (lawWith (above g C Q ν key) (Prod.map some id <$> M'.fake C [] j (.commit a) (M'.sums a)) (T', swap (s.desk.commits j a).book ρ, vaultOf s)) := by
    intro s' M'
    show Coupled _ 1 0 _ (lawWith _ _ (T', swap s'.desk.book ρ, vaultOf s'))
    have al := (Always.commit_ok i hw hy).1
    have mx : (s.desk.commits j a).matrix = s.desk.matrix := by simp only [Desk.commits, Desk.matrix]; split_ifs <;> rfl
    have dk : M'.desk = { s'.desk with book := swap s'.desk.book ρ', shifts := U } := by
      simp only [M', s', d, Desk.commits, show (swap s.desk.book ρ').committed = s.desk.book.committed from rfl]; split_ifs <;> rfl
    refine after_send e al (twin_commit ⟨t.alike.who, t.alike.sent, t.alike.shut, t.alike.opened, t.alike.set⟩ ⟨by rw [dk]; exact mx.symm, fun c => by rw [dk]; rfl⟩
      ((update_self ..).trans hx)) ((Set.union_empty _).trans t.passed) ⟨ρ', U, dk⟩ t.shared t.named (fun b hb => ?_) (t.recs.commit al)
    have js (b z) : s'.commitJob z b = s.commitJob z b := by simp only [State.commitJob, s', mx]; rfl
    rw [js]
    by_cases q : b = a
    · subst q; exact (update_self ..).trans hx
    · have hb' : b ∈ s.desk.book.committed := by
        simp only [s', Desk.commits] at hb
        split_ifs at hb
        exacts [hb, hb.resolve_left q]
      exact (update_of_ne q ..).trans ((t.sums b hb').trans (by simp only [s', hy b hb']))
  simp only [show (M.named (.attempt a)).bind (Named.split C C') = some u by rw [t.named, hm]; exact hu, Option.elim]
  rw [lawWith_seq (above g C Q ν key)]
  erw [above_call]
  by_cases ha : a ∈ s.desk.book.committed
  · have st : Book.step C Q (.commit a u) (swap s.desk.book ρ) = pure (none, swap s.desk.book ρ) := by
      simp only [Book.step, hk', act]; rw [if_neg fun z => z.2.1 ha]
    have := go s.noise (fun _ _ => rfl) (M.sums a) (t.sums a ha)
    dsimp only at this
    rw [show (s.desk.commits j a).book = s.desk.book from if_pos ha] at this
    simp only [st, if_pos ha, pure_bind, lawWith_pure, PMF.pure_map, PMF.pure_bind, Option.getD_none]
    exact this
  · have st : Book.step C Q (.commit a u) (swap s.desk.book ρ) = (fun x => (some x, swap (s.desk.commits j a).book ρ)) <$> vault (.commit a C u) := by
      simp only [Book.step, hk', act, Desk.commits, if_neg ha]
      rw [if_pos ⟨(i.1.of_named nm).1, ha, hw.2.2.resolve_left ha⟩, Split.fixed_same us]; simp only [swap, hk]
    rw [if_neg ha, bind_map_left, lawWith_sample_seq, st]
    erw [map_vault]
    simp only [State.noises, hm, Option.bind_some, hu, Option.map_some, Option.getD_some, sampledBy, Vault.sampled, bind, pure, PMF.map_bind, PMF.pure_map,
      PMF.bind_bind, PMF.pure_bind]
    refine bind_same (each p.N fun l => if l ∈ C then PMF.pure 0 else ν (u.shares a s.vault.nonces l)) fun y hy => ?_
    refine go (update s.noise a y) (fun b hb => update_of_ne (by rintro rfl; exact ha hb) ..) _ ?_
    have z (l) (h : l ∈ C) : y l = 0 := by have := each_support hy l; rw [if_pos h] at this; exact (PMF.mem_support_pure_iff ..).1 this
    rw [update_self]
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · simp only [Job.sums, State.commitJob, modq, Pi.sub_apply, Int.cast_sum, vaultOf]
      rw [sum_subset sdiff_subset fun l h n => by rw [z l (by simpa [h] using n)]; simp]
    · simp only [Job.sums, State.commitJob, modq, Pi.add_apply, Int.cast_sum, vaultOf, Desk.matrix, hk]
      rw [sum_subset sdiff_subset fun l h n => by rw [z l (by simpa [h] using n)]; simp]; rfl

end LargeTables.Wire.Ends.Relay
