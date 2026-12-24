import Refine.MoulinHelped.Join.TakeOrder
open MoulinMajority MoulinHelped
/-! # The take of a reply, with and without the test of the audit's draw -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.Helped.Msg
variable {G : Setup} {β γ : Type} (X : Tables)

/-- Where the coordinator's string of 64 bytes is the last field, it is the end of the common part. -/
theorem cut_word {l : Link G} {c p : Bytes} {x : Cut G} (hx : l.cut c p = some x) {F : List (MoulinHelped.Field G)}
    (hf : l.fields = F ++ [.word 64]) (hF : ∀ f ∈ F, ∀ n, f ≠ .word n) : x.word = c.drop (c.length - 64) := by
  unfold Link.cut at hx
  simp only [Option.bind_eq_bind, Option.pure_def] at hx
  rcases h1 : cutBy _ c with _ | p1 <;> rw [h1] at hx <;> simp only [Option.bind_none, Option.bind_some] at hx
  · cases hx
  rcases h2 : cutBy _ p with _ | p2 <;> rw [h2] at hx <;> simp only [Option.bind_none, Option.bind_some] at hx
  · cases hx
  cases hx
  rw [hf, List.flatMap_append] at h1
  unfold Cut.word Cut.find
  dsimp only
  rw [hf, List.flatMap_append]
  generalize hA : (F.flatMap fun f => (((f.senders l.task).map some ++ [none]).zip (f.common l.task)).map (f, ·)) = A at h1 ⊢
  have hA' : ∀ y ∈ A, y.1 ∈ F := by
    intro y hy; rw [← hA] at hy
    obtain ⟨f, hf, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
    exact hf
  simp only [List.flatMap_cons, List.flatMap_nil, Field.senders, Field.common, List.map_nil, List.nil_append, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.append_nil, List.map_append] at h1 ⊢
  unfold cutBy at h1
  dsimp only at h1
  split_ifs at h1 with hc
  cases h1
  generalize pieces _ c = q at hc ⊢
  obtain ⟨hq, hall⟩ := hc
  have u1 := (List.forall₂_take_append _ _ _ hall.flip).flip.length_eq
  have u2 := (List.forall₂_drop_append _ _ _ hall.flip).flip
  rw [List.length_map] at u1 u2
  obtain ⟨w, r, hw, hr, e⟩ := List.forall₂_cons_left_iff.1 u2
  cases List.forall₂_nil_left_iff.1 hr
  have hw : w.length = 64 := by simpa [Form.size] using hw.1
  rw [← List.take_append_drop A.length q, e] at hq ⊢
  rw [List.zip_append (by rw [List.length_map]; exact u1), List.findSome?_append, List.findSome?_eq_none_iff.2]
  · simp [← hq, hw]
  · intro y hy
    obtain ⟨z, hz, e⟩ := List.mem_map.1 (List.of_mem_zip hy).1
    have := hF _ (hA' z hz)
    rw [← e]
    rcases hz1 : z.1 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact absurd hz1 (this _)
theorem third_word {l : Link G} {c p : Bytes} {x : Cut G} (hx : l.cut c p = some x) (hn : l.n = 2) (h0 : l.attempts = 0)
    (ht : l.task.attempts ≠ 0) : x.word = c.drop (c.length - 64) := by
  have hf : l.fields = l.task.rounds.getD 2 [] := by unfold Link.fields; rw [if_pos h0, hn]
  rcases e : l.task with ρ | ⟨S, key, K, _ | k, w, T⟩ | ⟨S, key, ρ⟩ <;> rw [e] at hf ht
  · exact absurd rfl ht
  · exact cut_word hx (F := [_, _, _]) hf (by simp)
  · exact cut_word hx (F := [_, _, _]) hf (by simp)
  · exact absurd rfl ht

/-- The third reply of a batch passes its tests, and a draw of the audit finds no byte. -/
def SpentAt (H : Here G) (common private' : Bytes) : Prop := H.l.n = 2 ∧ H.l.task.attempts ≠ 0 ∧
  ¬ Served (X.gOf "audit" [H.l.sid, common.drop (common.length - 64)]) H.l.task.audits H.l.task.candidates 0 ∧
  ∃ y H', ∀ L, next X (Run.prog (Here.takeHead0 common private') H) L = .done (.ok (y, H')) L

def headRestS (common : Bytes) (H : Here G) (x : Cut G) (bad : Finset (Party G)) : Run G (Landing G) := do
  let l := H.l; let t := l.task
  let sid ← lift (if l.n = 0 then hashAt "rid" (l.parts ++ (t.partyList ++ t.receiverList).map x.bytes) else pure l.sid)
  let dg ← lift (hashAt "view" [if l.n = 0 then sid else l.digest, common])
  let n := l.n
  let l := { l with sid := sid, n := n + 1, digest := dg }
  let a ← lift (if n = 2 ∧ t.attempts ≠ 0 then gAt "audit" [sid, x.word] else pure 0)
  let r := l.common x { pk := fun _ => [] } a common
  let l := { l with ditherSalt := (if n = 1 then x.word else l.ditherSalt), audited := (if n = 2 then r.audited else l.audited) }
  let lst := if H.spread then l.received x false else r.list
  lift (need (¬ (H.lists ∧ lst l.party ≠ l.last.entry l.party)) (.failed .inconsistent))
  match ((H.echo.erase l.party).filter (· ∈ bad)).min with
  | some j => if t.attempts = 0 then lift (halt .falseTag) else do
      let _ ← lift (query (.leave (some (le 1 (t.number j))))); lift (halt .blame)
  | none => do
    lift (need (n = 2 ∧ t.attempts ≠ 0 → Served a t.audits t.candidates 0) .spent)
    set { H with l := l }
    pure ⟨n, x, r, lst⟩
theorem takeHeadS_eq (common private' : Bytes) :
    (Here.takeHead common private' : Run G (Landing G)) = lTests common private' (headRestS common) := rfl

theorem headRestS_ends (common : Bytes) (H : Here G) (x : Cut G) (bad : Finset (Party G)) (L : Line) :
    next X (Run.prog (headRestS common H x bad) H) L =
      if (¬ headT2 X common H x ∧ ((H.echo.erase H.l.party).filter (· ∈ bad)).min = none) ∧ (H.l.n = 2 ∧ H.l.task.attempts ≠ 0) ∧
          ¬ Served (auditOf X H.l x) H.l.task.audits H.l.task.candidates 0 then .done (.error .spent) L
      else next X (Run.prog (headRest common H x bad) H) L := by
  have hridL : EndsP X (if H.l.n = 0 then hashAt "rid" (H.l.parts ++ (H.l.task.partyList ++ H.l.task.receiverList).map x.bytes) else pure H.l.sid)
      L (.ok (ridOf X H.l x)) L := by
    unfold ridOf; split_ifs
    · exact endsP_map (endsP_query (ends_fn _ _)) _
    · exact endsP_pure _ _
  have hdgL : EndsP X (hashAt "view" [if H.l.n = 0 then ridOf X H.l x else H.l.digest, common]) L (.ok (dgOf X H.l x common)) L :=
    endsP_map (endsP_query (ends_fn _ _)) _
  have haL : EndsP X (if H.l.n = 2 ∧ H.l.task.attempts ≠ 0 then gAt "audit" [ridOf X H.l x, x.word] else pure 0) L
      (.ok (auditOf X H.l x)) L := by
    unfold auditOf; split_ifs
    · have := endsP_query (X := X) (ends_fn (.g (label "audit") (encode [ridOf X H.l x, x.word])) L)
      rw [call_g X _ label_audit_ne] at this
      exact this
    · exact endsP_pure _ _
  rw [(headRest_ends X common H x bad L).2]
  have all : ∀ e L', (e, L') = (if (¬ headT2 X common H x ∧ ((H.echo.erase H.l.party).filter (· ∈ bad)).min = none) ∧
      (H.l.n = 2 ∧ H.l.task.attempts ≠ 0) ∧ ¬ Served (auditOf X H.l x) H.l.task.audits H.l.task.candidates 0 then (.error .spent, L)
      else headOut X common H x bad L) → EndsR X (headRestS common H x bad) H L e L' := by
    intro e L' he
    unfold headRestS
    refine endsR_bind_ok (endsR_lift hridL) ?_
    refine endsR_bind_ok (endsR_lift hdgL) ?_
    refine endsR_bind_ok (endsR_lift haL) ?_
    by_cases h1 : headT2 X common H x
    · rw [if_neg fun u => u.1.1 h1, headOut_t2 X common H x bad L h1] at he
      cases he
      refine endsR_bind_err (endsR_lift_err ?_)
      unfold need
      rw [if_neg]
      · exact endsP_halt _ _
      · exact not_not.2 h1
    refine endsR_bind_ok (a := ()) (l₁ := L) (H₁ := H) (endsR_lift ?_) ?_
    · unfold need
      rw [if_pos]
      · exact endsP_pure _ _
      · exact h1
    rcases hm : ((H.echo.erase H.l.party).filter (· ∈ bad)).min with _ | j
    · have s := endsP_need (X := X) (H.l.n = 2 ∧ H.l.task.attempts ≠ 0 → Served (auditOf X H.l x) H.l.task.audits H.l.task.candidates 0) .spent L
      by_cases hs : H.l.n = 2 ∧ H.l.task.attempts ≠ 0 → Served (auditOf X H.l x) H.l.task.audits H.l.task.candidates 0
      · rw [if_pos hs] at s
        rw [if_neg fun u => u.2.2 (hs u.2.1), headOut_ok X common H x bad L h1 hm] at he
        cases he
        exact endsR_bind_ok (endsR_lift s) (endsR_bind_ok (endsR_set _ _ _) (endsR_pure _ _ _))
      · rw [if_neg hs] at s
        rw [if_pos ⟨⟨h1, hm⟩, by by_contra u; exact hs fun v => absurd v u, fun u => hs fun _ => u⟩] at he
        cases he
        exact endsR_bind_err (endsR_lift_err s)
    · rw [if_neg (fun u => by rw [hm] at u; cases u.1.2), headOut_t4 X common H x bad L j h1 hm] at he
      by_cases ht : H.l.task.attempts = 0
      · rw [if_pos ht] at he; cases he
        simp only [ht, ↓reduceIte]; exact endsR_lift_err (endsP_halt _ _)
      · rw [if_neg ht] at he; cases he
        simp only [ht, ↓reduceIte]
        exact endsR_bind_ok (endsR_lift (endsP_query (ends_leave _ _))) (endsR_lift_err (endsP_halt _ _))
  split_ifs with hc
  · exact (all _ _ (if_pos hc).symm).2
  · exact (all _ _ (if_neg hc).symm).2

/-- The tests on bytes halt whatever follows, or pass on to it with one cut and one set of false tags. -/
theorem tests_cases (H : Here G) (c p : Bytes) : (∃ e, Mute e ∧ ∀ (α : Type) (κ : Here G → Cut G → Finset (Party G) → Run G α) L,
      next X (Run.prog (lTests c p κ) H) L = .done (.error e) L) ∨
    ∃ x bad, H.l.cut c p = some x ∧ ∀ (α : Type) (κ : Here G → Cut G → Finset (Party G) → Run G α) L,
      next X (Run.prog (lTests c p κ) H) L = next X (Run.prog (κ H x bad) H) L := by
  have hS : Same H.l H.l := by constructor <;> first | rfl | exact fun _ => rfl
  rcases hx : H.l.cut c p with _ | x
  · refine .inl ⟨.malformed, .inl rfl, fun α κ L => ?_⟩
    unfold lTests
    rw [next_run_bind_ok X (endsR_get H L)]; simp only [hx]; rfl
  rcases hy : x.listed H.l.party with _ | y
  · refine .inr ⟨x, badOf X H.l H x, rfl, fun α κ L => ?_⟩
    unfold lTests
    rw [next_run_bind_ok X (endsR_get H L)]; simp only [hx, hy]
    exact next_run_bind_ok X (endsR_lift (spoiled_ends X H.l H x hS L))
  obtain ⟨e, he⟩ := gives_entry X H H.l.last y.1
  by_cases hye : y.2 = e
  · refine .inr ⟨x, badOf X H.l H x, rfl, fun α κ L => ?_⟩
    unfold lTests
    rw [next_run_bind_ok X (endsR_get H L)]; simp only [hx, hy]
    rw [next_run_bind_ok X (endsR_lift (he L)), next_run_bind_ok X (endsR_lift (by
      have := endsP_need (X := X) (y.2 = e) .changed L; rwa [if_pos hye] at this))]
    exact next_run_bind_ok X (endsR_lift (spoiled_ends X H.l H x hS L))
  · refine .inl ⟨.changed, .inr rfl, fun α κ L => ?_⟩
    unfold lTests
    rw [next_run_bind_ok X (endsR_get H L)]; simp only [hx, hy]
    rw [next_run_bind_ok X (endsR_lift (he L))]
    exact next_run_bind_err X (endsR_lift_err (by
      have := endsP_need (X := X) (y.2 = e) .changed L; rwa [if_neg hye] at this))

/-- The take halts on a spent draw of the audit, and else goes on as the take without that test. -/
theorem take_spent_at (K : Kem) (H : Here G) (common private' : Bytes) (h0 : H.l.n = 2 → H.l.attempts = 0)
    (g : Broadcast G × (Party G → Vals) → Run G β) (L : Line) :
    next X (Run.prog (Here.take K common private' >>= g) H) L = if SpentAt X H common private' then .done (.error .spent) L
      else next X (Run.prog (Here.take0 K common private' >>= g) H) L := by
  have key : next X (Run.prog (Here.takeHead common private') H) L = if SpentAt X H common private' then .done (.error .spent) L
      else next X (Run.prog (Here.takeHead0 common private') H) L := by
    unfold SpentAt
    rw [takeHeadS_eq, takeHead_eq]
    rcases tests_cases X H common private' with ⟨e, -, h⟩ | ⟨x, bad, hx, h⟩
    · rw [if_neg, h, h]
      rintro ⟨-, -, -, y, H', u⟩
      have := u L; rw [h] at this; cases this
    simp only [h]
    rw [headRestS_ends]
    refine if_congr ⟨fun ⟨a, b, c⟩ => ⟨b.1, b.2, ?_, ⟨H.l.n, x, commonL X H x common, headList X common H x⟩,
      { H with l := headLink X common H x }, fun L => ?_⟩, fun ⟨a, b, c, y, H', u⟩ => ⟨?_, ⟨a, b⟩, ?_⟩⟩ rfl rfl
    · rwa [auditOf, if_pos b, ridOf, if_neg (by omega), third_word hx b.1 (h0 b.1) b.2, ← call_g X _ label_audit_ne] at c
    · have := (headRest_ends X common H x bad L).2
      rwa [headOut_ok X common H x bad L a.1 a.2] at this
    · have := (headRest_ends X common H x bad L).2
      rw [u L] at this
      by_cases h1 : headT2 X common H x
      · rw [headOut_t2 X common H x bad L h1] at this; cases this
      refine ⟨h1, ?_⟩
      rcases hm : ((H.echo.erase H.l.party).filter (· ∈ bad)).min with _ | j
      · rfl
      · rw [headOut_t4 X common H x bad L j h1 hm, if_neg b] at this; cases this
    · rwa [auditOf, if_pos ⟨a, b⟩, ridOf, if_neg (by omega), third_word hx a (h0 a) b, ← call_g X _ label_audit_ne]
  unfold Here.take Here.take0
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, next_run_bind, key]
  split_ifs
  · rfl
  · rw [next_run_bind]
/-- The same without the name of the event. -/
theorem take_spent (K : Kem) (common private' : Bytes) (g : Broadcast G × (Party G → Vals) → Run G β) (H : Here G) (L : Line) :
    (∃ L', next X (Run.prog (Here.take K common private' >>= g) H) L = .done (.error .spent) L') ∨
      next X (Run.prog (Here.take K common private' >>= g) H) L = next X (Run.prog (Here.take0 K common private' >>= g) H) L := by
  unfold Here.take Here.take0
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, next_run_bind, next_run_bind X (Here.takeHead0 common private'),
    takeHeadS_eq, takeHead_eq]
  rcases tests_cases X H common private' with ⟨e, -, h⟩ | ⟨x, bad, -, h⟩
  · rw [h, h]; exact .inr rfl
  · rw [h, h, headRestS_ends]
    split_ifs
    exacts [.inl ⟨L, rfl⟩, .inr rfl]
/-- The same, with the place of the event. -/
theorem take_spent_where (K : Kem) (common private' : Bytes) (g : Broadcast G × (Party G → Vals) → Run G β) (H : Here G) (L : Line) :
    (next X (Run.prog (Here.take K common private' >>= g) H) L = .done (.error .spent) L ∧ H.l.n = 2 ∧ H.l.task.attempts ≠ 0) ∨
      next X (Run.prog (Here.take K common private' >>= g) H) L = next X (Run.prog (Here.take0 K common private' >>= g) H) L := by
  unfold Here.take Here.take0
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, next_run_bind, next_run_bind X (Here.takeHead0 common private'),
    takeHeadS_eq, takeHead_eq]
  rcases tests_cases X H common private' with ⟨e, -, h⟩ | ⟨x, bad, -, h⟩
  · rw [h, h]; exact .inr rfl
  · rw [h, h, headRestS_ends]
    split_ifs with u
    exacts [.inl ⟨rfl, u.2.1⟩, .inr rfl]
/-- In a batch, where the tests of a reply do not pass, the halt is one of four. -/
theorem head_halts (K : Kem) (H : Here G) (common private' : Bytes) (ht : H.l.task.attempts ≠ 0)
    (h : ¬ ∃ y H', ∀ L, next X (Run.prog (Here.takeHead0 common private') H) L = .done (.ok (y, H')) L)
    (g : Broadcast G × (Party G → Vals) → Run G β) (L : Line) :
    ∃ e L', next X (Run.prog (Here.take0 K common private' >>= g) H) L = .done (.error e) L' ∧
      (Mute e ∨ e = .failed .inconsistent ∨ e = .blame ∧ ∃ b, L'.left = some (some [b])) := by
  unfold Here.take0
  rw [LawfulMonad.bind_assoc, next_run_bind]
  rw [takeHead_eq] at h ⊢
  rcases tests_cases X H common private' with ⟨e, m, u⟩ | ⟨x, bad, -, u⟩
  · rw [u]; exact ⟨e, L, rfl, .inl m⟩
  simp only [u] at h ⊢
  rw [(headRest_ends X common H x bad L).2]
  by_cases h1 : headT2 X common H x
  · rw [headOut_t2 X common H x bad L h1]; exact ⟨_, _, rfl, .inr (.inl rfl)⟩
  rcases hm : ((H.echo.erase H.l.party).filter (· ∈ bad)).min with _ | j
  · exact absurd ⟨_, _, fun L => by rw [(headRest_ends X common H x bad L).2, headOut_ok X common H x bad L h1 hm]⟩ h
  · rw [headOut_t4 X common H x bad L j h1 hm, if_neg ht]; exact ⟨_, _, rfl, .inr (.inr ⟨rfl, _, rfl⟩)⟩
end Refine.Helped
