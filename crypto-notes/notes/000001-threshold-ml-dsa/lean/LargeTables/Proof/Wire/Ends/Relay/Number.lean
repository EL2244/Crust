import LargeTables.Proof.Wire.Ends.Relay.Calm
import LargeTables.Proof.Wire.Turns

/-! # Step 2 on both sides -/
noncomputable section
namespace LargeTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Shares Position lookUp)
open MoulinCores (Chal)
open LargeTables.Wire.Ends.Laws (afterNumber law_number step_number_refused)
open LargeTables.Signer.Using (baseOf tossed send_called)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key}
  {s : State R} {B : Rec R} {N : Mem R} {M : Notes R} {ρ : Name → Option (Record p)} {S : Side R} {T : Cells R} {T' : Tbl R}

theorem after_number {j l J chals P} {c' : Relay R (Option (Message R) × Notes R)} (e : Same T T') (al : B.Allows C (.send j l J chals))
    (tw : Twin C C' (Sent C B M j l J chals P) (lockSend C C' byTraces j l J chals B N) c') (ps : M.passed ∪ P = (B.sent C j l J chals).passed)
    (desk : ∃ ρ' U, M.desk = { s.desk with book := swap s.desk.book ρ', shifts := U }) (sh : M.shared = s.shared) (nm : M.named = s.named)
    (sums : ∀ a ∈ s.desk.book.committed, M.sums a = (s.commitJob (s.noise a) a).sums C a) (recs : Recs C (B.sent C j l J chals) M.toss ρ) :
    Coupled (Pairs C) 1 0 (lawWith (below C C') ((fun u => ((some ⟨l, u⟩ : Option (Message R)), s)) <$> post (.send j l J chals)) ((B, N), S, T))
      (lawWith (above g C Q ν key) c' (T', swap s.desk.book ρ, vaultOf s)) := by
  rw [lawWith_map, below_send N al, PMF.map_comp, ← PMF.map_id (lawWith (above g C Q ν key) c' _)]
  refine Coupled.map ((tw g Q ν key S T T' _ e).mono ?_ le_rfl le_rfl)
  rintro a ⟨b, U, _⟩ ⟨c, d, rfl⟩
  exact ⟨c.message.symm, d, rfl, ρ, rfl, c.alike, c.passed.trans ps, c.desk ▸ desk, c.shared.trans sh, c.named.trans nm, c.sums ▸ sums, c.toss ▸ recs⟩
theorem trace_values (hR : R.Ok) (k : Kept g C C' key s) {a κ} (ha : s.named (.attempt a) ≠ none) (hκ : s.named (.kit κ) ≠ none) (c : Chal) :
    ((R.long.tr ((s.values key).masked a κ c)).val : Long) = statistic key.2 (s.vault.nonces a) c + (s.vault.kits κ).mask := by
  obtain ⟨⟨m, seen⟩, e⟩ := Option.ne_none_iff_exists'.1 ha
  obtain ⟨⟨m', seen'⟩, e'⟩ := Option.ne_none_iff_exists'.1 hκ
  obtain ⟨a₁, a₂, a₃, -⟩ := k.named _ m seen e
  obtain ⟨b₁, b₂, b₃, -⟩ := k.named _ m' seen' e'
  cases m with
  | kit | coin => cases a₁
  | attempt a' at' x₁ x₂ u y =>
    cases m' with
    | attempt | coin => cases b₁
    | kit κ' lane rho y' =>
      cases a₁; cases b₁
      have v : (s.values key).masked a κ c = Sums.varpi lane (rho (cutKits seen' s.vault.kits)) at'.u (u key.2 (cutNonces seen s.vault.nonces)) key.2 c := by
        simp only [Mine.masked, State.values, e, e', Sums.varpi, Option.map_some, Option.getD_some, zero_add]
      rw [v, Sums.tr_varpi hR (a₂ key.2 _).2.2 (b₂ _), cutNonces, cutKits, if_pos a₃, if_pos b₃]
theorem true_numbers (hR : R.Ok) (k : Kept g C C' key s) {l : Listing p} (hl : ∀ y ∈ l.all, s.named y ≠ none) {chals : List Chal} (len : chals.length = l.positions.length) :
    ((l.positions.zip chals).map fun x => statistic key.2 (s.vault.nonces x.1.attempt) x.2 + (s.vault.kits x.1.kit).mask) = (s.listJob key l).numbers chals := by
  refine List.ext_getElem (by simp [Job.numbers, len]) fun i a b => ?_
  have lt : i < l.positions.length := by simp [len] at a; exact a
  have ps : position (baseOf l) i = l.positions[i] := List.getD_eq_getElem _ _ lt
  simp only [Job.numbers, List.getElem_map, List.getElem_zip, List.getElem_zipIdx, zero_add, State.listJob, if_pos lt]
  rw [trace_values hR k (hl _ (mem_all_at lt).1) (hl _ (mem_all_at lt).2), ps]
theorem number_swap {K : Book p} {j n l t D picks} (ρ) (h : none ∉ picks) : let o : Open p := ⟨tossed l t, picks.filterMap id⟩
    let d := (l.positions.zip o.chals).map fun x : Position × Chal => D x.1 x.2
    afterNumber C (swap K ρ) j n l t D picks = (ρ n).elim (some (o, none), swap (K.send j n o) ρ) fun r => if (K.send j n o).Agreed C o.view then
      (some (o, some d), swap (K.send j n o) (update ρ n (some { r with numbers := o.chals.zip d, true := t = r.toss }))) else (some (o, none), swap (K.send j n o) ρ) := by
  rw [afterNumber, if_neg h]; rfl

variable (F : Fine (R := R) C C') (i : Inv g C C' key s B) (t : Tied C s B N M ρ) (e : Same T T')
include F i t e
theorem turn_number (j n toss) : Turns g C C' Q ν key (.move (.late (.number j n toss))) s B N M ρ S T T' := by
  change Coupled (Pairs C) 1 0 _ _
  obtain ⟨ρ₀, U₀, d⟩ := t.desk
  have bk : M.desk.book = swap s.desk.book ρ₀ := by rw [d]
  simp only [outerTurn, outerMove, Notes.turn, Notes.move]
  rw [lawWith_sample_seq, lawWith_seq (above g C Q ν key), booked]
  erw [above_call]
  by_cases z : ∃ o ∈ s.desk.book.lists j n, o.view.toss = none
  swap
  · have r (o) (ho : s.desk.book.lists j n = some o) : o.view.toss ≠ none := fun x => z ⟨o, ho, x⟩
    rw [step_number_refused r, step_number_refused (B := swap s.desk.book ρ) r]
    simp only [lawWith_pure, PMF.pure_map, PMF.pure_bind, Option.elim, bk]
    erw [if_neg z]
    exact .pure ⟨rfl, e, rfl, ρ, rfl, t⟩
  obtain ⟨o, ho, ht⟩ := id z
  obtain ⟨oc, oi, ob, -⟩ := i.1.loc.opened j n o ho
  obtain ⟨c₁, c₂, c₃, -⟩ := i.1.loc.called j _ oc
  have nm := i.1.called_named oc
  obtain ⟨k₀, hk⟩ := Option.ne_none_iff_exists'.1 (i.1.of_named (nm _ List.mem_cons_self)).2.2
  obtain rfl := i.1.keyed k₀ hk
  rw [law_number (h := half g) (D := fun _ _ => 0) (fun _ _ => rfl) id (fun _ U => U) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ _ => (PMF.map_id _).symm) (fun _ _ _ => rfl) hk ho ht,
    law_number (h := sampledBy g ν key) (t := vaultOf s) (B := swap s.desk.book ρ) (D := fun x c => statistic key.2 (s.vault.nonces x.attempt) c + (s.vault.kits x.kit).mask)
      (fun _ _ => rfl) (·.shifts) (fun V U => { V with shifts := U }) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ => rfl) hk ho ht]
  simp only [PMF.map_comp, PMF.bind_map]
  refine bind_same _ fun r hr => ?_
  have gr := (picking_run _ hr).1
  simp only [comp_apply]
  by_cases q : none ∈ r.1
  · have cp : M.copy C Q (.close j n) = M.onBook (swap (s.desk.book.leave j n fun _ => False) ρ₀) :=
      copy_eq (r := ()) (by rw [bk]; simp only [Book.step, show (swap s.desk.book ρ₀).key = some key.pub from hk, act]; rfl)
    simp only [afterNumber, if_pos q, Option.elim, bk, cp]
    erw [if_pos z]
    exact .pure ⟨rfl, e, rfl, ρ, rfl, t.move _ _ ρ₀ fun a ha => ⟨ha, rfl, rfl⟩⟩
  have pk := picked_of hr q
  set chals := r.1.filterMap id
  set l := o.view.list
  set J := s.listJob key l
  let o' : Open p := ⟨tossed l toss, chals⟩
  have al : B.Allows C (.send j (.number (tossed l toss)) J chals) := (Always.number_ok (ρ := ρ) i ho ht gr pk).1
  have late (u : View p) (x : u.list = l) (a : u ∈ s.desk.book.called j) : u.toss = none := by rw [(ob u a (x ▸ oi)).1 ht]; exact ht
  have mj : j ∈ l.signers \ C := mem_sdiff.2 ⟨c₁, c₂⟩
  have last : B.Last C (.number (tossed l toss)) l.signers j ↔ (s.desk.book.send j n o').Agreed C o'.view := by
    refine ⟨fun x k hk => (send_called ..).2 ?_, fun x k hk => ?_⟩
    · by_cases y : k = j
      exacts [.inl ⟨y, rfl⟩, .inr ((i.2.numbers k _).1 (x (mem_erase.2 ⟨y, hk⟩))).1]
    · exact (i.2.numbers k _).2 ⟨((send_called ..).1 (x k (mem_of_mem_erase hk))).resolve_left fun y => ne_of_mem_erase hk y.1, nofun, rfl⟩
  have left : ∃ x ρL, afterNumber C s.desk.book j n l toss (fun _ _ => 0) r.1 = (some (o', x), swap (s.desk.book.send j n o') ρL) := by
    rw [show afterNumber C s.desk.book j n l toss (fun _ _ => 0) r.1 = _ from number_swap (K := s.desk.book) s.desk.book.records q]
    cases s.desk.book.records n with
    | none => exact ⟨_, _, rfl⟩
    | some x => dsimp only [Option.elim]; split_ifs <;> exact ⟨_, _, rfl⟩
  have right : ∃ D ρ', afterNumber C (swap s.desk.book ρ) j n l toss (fun x c => statistic key.2 (s.vault.nonces x.attempt) c + (s.vault.kits x.kit).mask) r.1 =
      (some (o', D), swap (s.desk.book.send j n o') ρ') ∧ Recs C (B.sent C j (.number (tossed l toss)) J chals) M.toss ρ' ∧
      (if M.toss n = some toss then D else none) =
        if B.Last C (.number (tossed l toss)) l.signers j ∧ (tossed l toss).toss = some J.coin then some (J.numbers chals) else none := by
    rw [number_swap ρ q]
    by_cases y : B.Last C (.number (tossed l toss)) l.signers j
    · have w (k) (hk : k ∈ l.signers \ C) : k ∈ B.who (.list l) := by
        refine (i.2.lists k _).2 ?_
        by_cases x : k = j
        exacts [x ▸ (i.1.loc.called j _ oc).2.2.2.1, (i.1.loc.called k _ ((i.2.numbers k _).1 (y (mem_erase.2 ⟨x, hk⟩))).1).2.2.2.1]
      obtain ⟨x, hx, xl⟩ := t.recs.complete l ⟨w, ne_empty_of_mem (w j mj)⟩
      obtain ⟨J₀, kn⟩ := t.recs.known _ x hx
      obtain rfl : J = J₀ := Option.some.inj ((Always.base_eq i oc).symm.trans (show B.bases l = _ from xl ▸ kn.base))
      have rc := t.recs.numbered al y hx xl (fun t' dn => by cases late (tossed l t') rfl ((i.2.numbers j _).1 (dn.1 mj)).1) fun u x dn => by
        have := (i.2.releases j u).1 (dn.1 (show j ∈ u.list.signers \ C from x ▸ mj))
        exact ((i.1.loc.form j u this.1).2.2 this.2).1 (late u x this.1)
      rw [show l.coin = n from oi] at hx rc kn
      rw [hx, Option.elim, if_pos (last.1 y), true_numbers F.rings i.1 nm pk.1]
      refine ⟨_, _, rfl, rc, if_congr ?_ rfl rfl⟩
      rw [kn.toss.2, kn.toss.1, and_iff_right y]; exact eq_comm
    · refine ⟨none, ρ, ?_, t.recs.numbering al y, by rw [ite_self, if_neg fun x => y x.1]⟩
      cases ρ n with
      | none => rfl
      | some x => exact if_neg (mt last.2 y)
  obtain ⟨x, ρL, lf⟩ := left
  obtain ⟨D, ρ', rt, rc, hD⟩ := right
  rw [lf, rt]
  exact after_number (s := s.onDesk { s.desk with book := swap (s.desk.book.send j n o') ρL, shifts := r.2 }) (M := M.onBook (M.desk.book.send j n o')) e al
    (twin_number ⟨t.alike.who, t.alike.sent, t.alike.shut, t.alike.opened, t.alike.set⟩ ⟨t.mine.2.2.symm, fun c => by simp only [J, State.listJob, Notes.onBook, d]⟩
      c₃.2.1 hD) ((Set.union_empty _).trans t.passed) ⟨ρ₀, U₀, by simp only [Notes.onBook, d]; rfl⟩ t.shared t.named t.sums rc

end LargeTables.Wire.Ends.Relay
