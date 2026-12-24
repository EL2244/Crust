import Ml87.Glaze.Joined.Proof.Wire.HonestSeats
import Ml87.Glaze.SmallPool.Proof.Wire.HonestNames
import Ml87.Glaze.SmallPool.Proof.Wire.HonestNet
-- At the constants of ML-DSA-87.
/-! # Starts, nonces, seats, the calls of members and the pass, on real messages

The steps of the same file of the joined form that read the layout, for both families. -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire.Squares
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin.Engine (World Crs Outputs Echo Task Sent lawD)
open MoulinUnaided.EngineWire (Suite Parties Message wire between)
open MoulinUnaided.EngineWire.Witness (flatStream answerTo nonces tagsFor)
open Glaze.Game.OnWire (limits desk)
variable [Cap] {Γ : Setting} {Φ : Suite (setup Γ ∅)} {r : ℕ} {s : Crs (setup Γ ∅)} {φ : ℕ} {T : Finset (Party Γ.ρ)} {B : Order Γ} {bad : Party Γ.ρ → Prop} {u : Stand Φ} {z : Record Φ}
  {cs : List (Moulin.Engine.Common (setup Γ ∅))} {st st' : Party Γ.ρ → Halted (setup Γ ∅)} {v : Party Γ.ρ → List ℕ} {id : Sid}

variable (φ T B) in
/-- The run of member `j` has started. -/
def Begun (z : Record Φ) (u : Stand Φ) (j : Party Γ.ρ) (y : Halted (setup Γ ∅)) : Prop :=
  (∃ a, u.p.runs[seatOf T j]? = some a ∧ Placed (task φ T B) a j [] y) ∧ u.D.first (seatOf T j) = bodyOf y ∧ z.runs[seatOf T j]? = some (j, task φ T B, [])
theorem start_path (onl : Γ.OnLines) (ok : (task (C := ∅) φ T B).Ok) (hr : #T ≤ r) (hW : s.W = 0) (hop : ∀ j ∈ T, ∃ x ∈ (lawD false (Moulin.Engine.drawn j)).support,
    Hop₁ ((Moulin.Engine.scene (rules r) s (task φ T B)).party j x).run (st j) ∧ OnEngine.Alive (st j)) : ∀ (l pre : List (Party Γ.ρ)) (z : Record Φ) u, T.sort (· ≤ ·) = pre ++ l →
    u.D.seeded = (desk s).seeded → u.p.runs.length = pre.length → z.runs.length = pre.length → (∀ j ∈ pre, Begun φ T B z u j (st j)) → ∃ z' u',
    Can r s bad (l.forM fun j => (fun _ => ()) <$> call (R := Net.Reply) (.start j T (number φ B))) z u () z' u' ∧ (∀ j ∈ T, Begun φ T B z' u' j (st j)) ∧ u'.p.runs.length = #T ∧ z'.toDesk = z.toDesk ∧
      u'.D.nonces = u.D.nonces ∧ u'.z = u.z ∧ u'.p.passed = u.p.passed ∧ u'.o = u.o ∧ Flow r s u u'
  | [], pre, z, u, e, _, len, _, h => ⟨z, u, .pure, fun j hj => h j (by simpa [e] using (mem_sort (· ≤ ·)).2 hj), by rw [len, ← length_sort (· ≤ ·), e, List.append_nil], rfl, rfl, rfl, rfl, rfl, .refl⟩
  | i :: l, pre, z, u, e, sd, len, len', h => by
    have nd := e ▸ sort_nodup T (· ≤ ·)
    have hi : i ∈ T := (mem_sort (· ≤ ·)).1 (by simp [e])
    have new : i ∉ pre := fun q => (List.nodup_append.1 nd).2.2 i q i (.head _) rfl
    have at' : seatOf T i = u.p.runs.length := by rw [seatOf, e, List.idxOf_append_of_notMem new, List.idxOf_cons_self, len]; rfl
    obtain ⟨x, hx, hp, al⟩ := hop i hi
    obtain ⟨b, own, pb, g⟩ := go_start (Φ := Φ) (r := r) (s := s) (o := u.o) (z := u.z) (p := u.p) rfl ok hi ((at' ▸ seatOf_lt hi).trans_le hr) hW sd hx hp al
    let u₁ : Stand Φ := ⟨{ u.D with first := update u.D.first u.p.runs.length (bodyOf (st i)) }, ⟨u.p.runs ++ [b], u.p.passed, own⟩, u.o, u.z⟩
    have does : Does r s (.start i (task φ T B)) u true u₁ := does_of (g.bind (.pure _))
    obtain ⟨z', u', c, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩ := start_path onl ok hr hW hop l (pre ++ [i]) { z with runs := z.runs ++ [(i, task φ T B, [])] } u₁ (by simp [e]) sd (by simp [u₁, len]) (by simp [len'])
      fun j hj => by
        obtain hj' | hj := List.mem_append.1 hj
        · obtain ⟨⟨a, ha, pa⟩, f, q⟩ := h j hj'
          have lt := (List.getElem?_eq_some_iff.1 ha).1
          exact ⟨⟨a, (List.getElem?_append_left lt).trans ha, pa⟩, (update_of_ne lt.ne ..).trans f, (List.getElem?_append_left (by omega)).trans q⟩
        · obtain rfl := List.mem_singleton.1 hj
          exact ⟨⟨b, by simp [u₁, at'], pb⟩, at' ▸ update_self .., by simp [at', len, ← len']⟩
    exact ⟨z', u', .bind (.map (fun _ => ()) (.call (y := true) fun K q => does.under K q)) c, k₁, k₂, k₃, k₄, k₅, k₆, k₇, (does.flow onl rfl).trans k₈⟩
theorem begin_path (onl : Γ.OnLines) (silent : ∀ j ∈ T, echoOf (st j) = none) : ∀ (l : List (Party Γ.ρ)) (z : Record Φ) u (y : Party Γ.ρ → Option (Message Φ)), l.Nodup → (∀ j ∈ l, j ∈ T) → Even u.z →
    u.p.runs.length = #T → (∀ j ∈ T, if j ∈ l then Begun φ T B z u j (st j) ∧ u.D.nonces (seatOf T j) = none else
      Put φ T B z u j [] (st j) (List.replicate 8 0) ∧ y j = some (sending Φ (task φ T B, []) j (st j) (List.replicate 8 0))) → ∃ y' z' u',
    Can r s bad (l.foldlM (fun y j => update y j <$> Option.join <$> call (R := Net.Reply) (.act (.begin (seatOf T j) (nonces (task (C := ∅) φ T B))))) y) z u y' z' u' ∧ Even u'.z ∧
      (∀ j ∈ T, Put φ T B z' u' j [] (st j) (List.replicate 8 0)) ∧ Sent' φ T B y' [] st (fun _ => List.replicate 8 0) ∧ z'.toDesk = z.toDesk ∧ u'.p = u.p ∧ u'.o = u.o ∧ Flow r s u u'
  | [], z, u, y, _, _, ev, _, h => ⟨y, z, u, .pure, ev, fun j hj => (h j hj).1, fun j hj => (h j hj).2, rfl, rfl, rfl, .refl⟩
  | i :: l, z, u, y, nd, sub, ev, len, h => by
    have hi := sub i (.head _)
    have hh := h i hi
    rw [if_pos (.head _)] at hh
    obtain ⟨⟨⟨a, ha, pa⟩, f, rec⟩, free⟩ := hh
    obtain ⟨z₁, ev', g⟩ := go_begin (r := r) (s := s) (o := u.o) (D := u.D) (ns := nonces (task (C := ∅) φ T B)) ev ha pa.dg ⟨free, by rw [pa.party]; exact if_pos hi, fun j k q => by
      unfold nonces at q; split at q <;> cases q; exact len ▸ seatOf_lt ‹_›⟩
    let u₁ : Stand Φ := ⟨{ u.D with nonces := update u.D.nonces (seatOf T i) (some (nonces (task (C := ∅) φ T B))), listed := update u.D.listed (seatOf T i) (List.replicate 8 0) }, u.p, u.o, z₁⟩
    have does : Does r s (.begin (seatOf T i) (nonces (task (C := ∅) φ T B))) u (some ⟨u.D.first (seatOf T i), List.replicate 8 0, [], []⟩) u₁ := does_of (g.bind (.pure _))
    obtain ⟨y', z', u', c, k₁, k₂, k₃, k₄, k₅, k₆, k₇⟩ := begin_path onl silent l { z with nonces := update z.nonces (seatOf T i) (nonces (task (C := ∅) φ T B)) } u₁
      (update y i (some ⟨u.D.first (seatOf T i), List.replicate 8 0, [], []⟩)) (List.nodup_cons.1 nd).2 (fun j hj => sub j (.tail _ hj)) ev' len fun j hj => by
        by_cases n : j = i
        · subst n
          rw [if_neg (List.nodup_cons.1 nd).1, update_self]
          refine ⟨⟨⟨a, ha, pa⟩, update_self .., update_self .., rec, update_self .., fun _ k => ?_, fun q => absurd rfl q⟩, by simp only [sending, silent j hj, f]; rfl⟩
          rw [List.getD, List.getElem?_replicate]; split_ifs <;> rfl
        · have ne : seatOf T j ≠ seatOf T i := fun e => n (seatOf_inj hj e)
          have q := h j hj
          simp only [List.mem_cons, n, false_or] at q
          rw [update_of_ne n]
          split <;> simp only [*, if_true, if_false] at q
          exacts [⟨q.1, (update_of_ne ne ..).trans q.2⟩, ⟨q.1.keep rfl (update_of_ne ne ..) (update_of_ne ne ..) rfl (update_of_ne ne ..), q.2⟩]
    exact ⟨y', z', u', .bind (.map _ (.map Option.join (a := some (some _)) (.call fun K q => does.under K q))) c, k₁, k₂, k₃, k₄, k₅, k₆, (does.flow onl trivial).trans k₇⟩
theorem seat_path (sv : Served (task (C := ∅) φ T B)) : ∀ (l : List (Party Γ.ρ)) (z : Record Φ), l.Nodup → (∀ j ∈ l, j ∈ T ∧ z.runs[seatOf T j]? = some (j, task φ T B, cs) ∧ seatOf T j ∈ z.ready ∧ z.seat (id, j) = none) →
    (∀ t ∈ z.task id, t = task φ T B) → ∃ z', Can r s bad (l.forM fun j => (fun _ => ()) <$> call (R := Net.Reply) (.seat id (seatOf T j))) z u () z' u ∧ z'.runs = z.runs ∧ z'.nonces = z.nonces ∧
      (l ≠ [] ∨ z.task id = some (task φ T B) → z'.task id = some (task φ T B)) ∧ ∀ j, j ∈ l ∨ z.seat (id, j) = some (seatOf T j) → z'.seat (id, j) = some (seatOf T j)
  | [], z, _, _, _ => ⟨z, .pure, rfl, rfl, fun h => h.resolve_left (· rfl), fun _ h => h.resolve_left nofun⟩
  | i :: l, z, nd, h, tk => by
    obtain ⟨hi, rec, rd, free⟩ := h i (.head _)
    let z₁ : Record Φ := { z with ready := z.ready.erase (seatOf T i), task := update z.task id (some (task φ T B)), seat := update z.seat (id, i) (some (seatOf T i)) }
    obtain ⟨z', c, e₁, e₂, k₁, k₂⟩ := seat_path sv l z₁ (List.nodup_cons.1 nd).2 (fun j hj => by
      have ne : j ≠ i := by rintro rfl; exact (List.nodup_cons.1 nd).1 hj
      obtain ⟨a₁, a₂, a₃, a₄⟩ := h j (.tail _ hj)
      exact ⟨a₁, a₂, mem_erase.2 ⟨fun e => ne (seatOf_inj a₁ e), a₃⟩, (update_of_ne (by simpa using ne) ..).trans a₄⟩) fun t q => by simpa [z₁] using q.symm
    refine ⟨z', .bind (.map (fun _ => ()) (.call (y := true) (z' := z₁) fun K q => ⟨K, q, ?_⟩)) c, e₁, e₂, fun _ => k₁ (.inr (update_self ..)), fun j hj => k₂ j ?_⟩
    · simp only [Net.forward, rec, Option.elim_some, if_pos (show _ ∧ _ ∧ _ ∧ _ from ⟨rd, free, tk, sv⟩)]
      exact mem_lawWith_map.2 ⟨((), _), by rw [lawWith_call]; exact (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩
    · by_cases e : j = i
      · subst e; exact .inr (update_self ..)
      · exact hj.imp (fun q => (List.mem_cons.1 q).resolve_left e) fun q => (update_of_ne (by simpa using e) ..).trans q
theorem take_turns (ord : order (task (C := ∅) φ T B) = B) (lk : Lined φ T B z u cs st v) (tk : z.task id = some (task φ T B)) (K) : ∀ (l : List (Party Γ.ρ)) (sp : Spoken Γ), l.Nodup →
    (∀ j ∈ l, j ∈ T ∧ z.seat (id, j) = some (seatOf T j) ∧ sp (id, j) = none) → ∃ sp', Joined.InTurn (fun i a b => (some (taken T u i), b) ∈ ((wired Φ r).own bad i (.take id T B) a).support) l
      (s, z, sp, u.pack K) (s, z, sp', u.pack K) ∧ ∀ j, sp' (id, j) = if j ∈ l then some [] else sp (id, j)
  | [], sp, _, _ => ⟨sp, rfl, fun _ => rfl⟩
  | i :: l, sp, nd, h => by
    obtain ⟨hi, seat, free⟩ := h i (.head _)
    obtain ⟨a, ha, -⟩ := (lk.put i hi).run
    obtain ⟨sp', t, q⟩ := take_turns ord lk tk K l (update sp (id, i) (some [])) (List.nodup_cons.1 nd).2 fun j hj =>
      ⟨(h j (.tail _ hj)).1, (h j (.tail _ hj)).2.1, (update_of_ne (by rintro ⟨⟩; exact (List.nodup_cons.1 nd).1 hj) ..).trans (h j (.tail _ hj)).2.2⟩
    refine ⟨sp', ⟨_, ?_, t⟩, fun j => ?_⟩
    · simp only [notMem_empty, if_false, tk, seat, Stand.pack, ha, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, ord, free, taken,
        show (task (C := ∅) φ T B).old = T from rfl, and_self, if_true]
      exact (PMF.mem_support_pure_iff ..).2 rfl
    · rw [q]; by_cases e : j = i
      · subst e; simp
      · simp [e]
theorem say_turns {x : Run Γ} {a : x.Ans} {pre : List (Run Γ)} (hx : ∀ i (z : Record Φ) (sp : Spoken Γ) w c, z.seat (id, i) = some c → sp (id, i) = some pre → (wired Φ r).own bad i x (s, z, sp, w) =
      (lawWith (playHand r s) (feed c x z) w).map fun y => (a, s, y.1.2, update sp (id, i) (some (pre ++ [x])), y.2)) : ∀ (l : List (Party Γ.ρ)) (sp : Spoken Γ) (g g' : Going Φ) K, l.Nodup → Plainly K →
    (∀ j ∈ l, j ∈ T ∧ g.1.seat (id, j) = some (seatOf T j) ∧ sp (id, j) = some pre) →
    Joined.InTurn (Turn r s φ T B cs (fedReply x) (fun _ => 0) (fun _ => default) fun j m z => z.after (seatOf T j) x (some m)) l g g' →
    ∃ sp' K', Plainly K' ∧ Joined.InTurn (fun i b b' => (a, b') ∈ ((wired Φ r).own bad i x b).support) l (s, g.1, sp, g.2.1.pack K) (s, g'.1, sp', g'.2.1.pack K') ∧
      (∀ j, sp' (id, j) = if j ∈ l then some (pre ++ [x]) else sp (id, j)) ∧ g'.1.toDesk = g.1.toDesk ∧
      ((∃ w, x = .vouch id w) → ∀ j ∈ T, (j ∈ l ∨ g.1.outbox (seatOf T j) = g.2.2 j) → g'.1.outbox (seatOf T j) = g'.2.2 j)
  | [], sp, _, _, K, _, k, _, h => by cases h; exact ⟨sp, K, k, rfl, fun _ => rfl, rfl, fun _ _ _ q => q.resolve_left nofun⟩
  | i :: l, sp, g, g', K, nd, k, h, ⟨g₁, ⟨m, does, _, e₁, e₂⟩, t⟩ => by
    obtain ⟨K₁, k₁, m₁⟩ := does.under (f := fun m => (m, g.1.after (seatOf T i) x m)) K k
    have dk : g₁.1.toDesk = g.1.toDesk := e₁ ▸ Record.after_desk ..
    obtain ⟨sp', K', k', t, q, dk', out⟩ := say_turns hx l (update sp (id, i) (some (pre ++ [x]))) g₁ g' K₁ (List.nodup_cons.1 nd).2 k₁ (fun j hj =>
      ⟨(h j (.tail _ hj)).1, (congrArg (·.seat (id, j)) dk).trans (h j (.tail _ hj)).2.1, (update_of_ne (by rintro ⟨⟩; exact (List.nodup_cons.1 nd).1 hj) ..).trans (h j (.tail _ hj)).2.2⟩) t
    refine ⟨sp', K', k', ⟨_, ?_, t⟩, fun j => ?_, dk'.trans dk, fun ⟨w, hw⟩ j hj c => out ⟨w, hw⟩ j hj ?_⟩
    · beta_reduce
      rw [hx i g.1 sp _ _ (h i (.head _)).2.1 (h i (.head _)).2.2]
      exact (PMF.mem_support_map_iff ..).2 ⟨_, m₁, by rw [e₁]⟩
    · rw [q]; by_cases e : j = i
      · subst e; simp
      · simp [e]
    · subst hw
      by_cases e : j = i
      · subst e; refine .inr ?_
        rw [e₁, e₂, update_self]; exact update_self ..
      · refine c.imp (fun q => (List.mem_cons.1 q).resolve_left e) fun q => ?_
        rw [e₁, e₂, update_of_ne e, ← q]; exact update_of_ne (fun n => e (seatOf_inj hj n)) ..
/-- One round in which the members answer their runs. -/
theorem say_round (onl : Γ.OnLines) (hS : #T ≤ 256) {x : Run Γ} {a : x.Ans} {pre : List (Run Γ)} {sp : Spoken Γ} (hx : ∀ i (z : Record Φ) (sp : Spoken Γ) w c, z.seat (id, i) = some c → sp (id, i) = some pre →
      (wired Φ r).own bad i x (s, z, sp, w) = (lawWith (playHand r s) (feed c x z) w).map fun y => (a, s, y.1.2, update sp (id, i) (some (pre ++ [x])), y.2)) (lk : Lined φ T B z u cs st v) (ne : cs ≠ [])
    (hop : ∀ j ∈ T, ∃ m k, st j = .inr (m, k) ∧ Calm m ∧ m.echo = none ∧ Hop₁ (k ⟨{ vals := said x }, 0, 0, (0, 0, 1, 0), 0, none⟩) (st' j) ∧ OnEngine.Alive (st' j))
    {l : List (Party Γ.ρ)} (nd : l.Nodup) (all : ∀ i, i ∈ l ↔ i ∈ T) (seat : ∀ j ∈ T, z.seat (id, j) = some (seatOf T j)) (said' : ∀ j ∈ T, sp (id, j) = some pre) {K} (k : Plainly K) :
    ∃ sp' z' u' v' K' y, Plainly K' ∧ Joined.InTurn (fun i b b' => (a, b') ∈ ((wired Φ r).own bad i x b).support) l (s, z, sp, u.pack K) (s, z', sp', u'.pack K') ∧ (∀ j ∈ T, sp' (id, j) = some (pre ++ [x])) ∧
      Lined φ T B z' u' (fedReply x :: cs) st' v' ∧ Sent' φ T B y (fedReply x :: cs) st' v' ∧ Flow r s u u' ∧ u'.o = u.o ∧ z'.toDesk = z.toDesk ∧
      ((∃ w, x = .vouch id w) → ∀ j ∈ T, z'.outbox (seatOf T j) = y j) := by
  obtain ⟨g, v', t, lk', sent, fl, eo⟩ := lk.round (r := r) (s := s) (x := fedReply x) (held := fun _ => 0) (tags := fun _ => default) (note := fun j m z => z.after (seatOf T j) x (some m)) onl hS
    (fun q => absurd q ne) rfl (fun j hj => by obtain ⟨m, k, e, -, q, -⟩ := hop j hj; exact ((lk.put j hj).plain ne (.inl (by rw [e]; exact q))).symm) (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun j hj => let ⟨m, k, e, c, q, h⟩ := hop j hj; ⟨m, k, e, c, fun _ he => (by rw [q] at he; cases he), h⟩) nd all fun _ => none
  obtain ⟨sp', K', k', t', q, dk, out⟩ := say_turns hx l sp _ g K nd k (fun j hj => ⟨(all j).1 hj, seat j ((all j).1 hj), said' j ((all j).1 hj)⟩) t
  exact ⟨sp', g.1, g.2.1, v', K', g.2.2, k', t', fun j hj => (q j).trans (if_pos ((all j).2 hj)), lk', sent, fl, eo, dk, fun w j hj => out w j hj (.inl ((all j).2 hj))⟩
theorem fetch_path : ∀ (l : List (Party Γ.ρ)) (y : Party Γ.ρ → Option (Message Φ)), ∃ y',
    Can r s bad (l.foldlM (fun y j => update y j <$> call (R := Net.Reply) (.fetch (seatOf T j))) y) z u y' z u ∧ ∀ j, j ∈ l ∨ y j = z.outbox (seatOf T j) → y' j = z.outbox (seatOf T j)
  | [], y => ⟨y, .pure, fun _ q => q.resolve_left nofun⟩
  | i :: l, y => by
    obtain ⟨y', c, q⟩ := fetch_path l (update y i (z.outbox (seatOf T i)))
    refine ⟨y', .bind (.map _ (.call fun K k => ⟨K, k, mem_lawWith_pure.2 rfl⟩)) c, fun j hj => q j ?_⟩
    by_cases e : j = i
    · subst e; exact .inr (update_self ..)
    · exact hj.imp (fun q => (List.mem_cons.1 q).resolve_left e) fun q => (update_of_ne e ..).trans q
/-- **The pass.** -/
theorem pass_path (ne : T.Nonempty) (hS : #T ≤ 256) (ord : Orderly (rules r) s (sheet u.p)) {κ : Party Γ.ρ → Ended (setup Γ ∅)} (lk : Lined φ T B z u cs (fun j => .inl (some (κ j))) v) {y}
    (sent : Sent' φ T B y cs (fun j => .inl (some (κ j))) v) (long : cs ≠ []) {out} (ho : ∀ j ∈ T, (κ j).out = some out) : ∃ e u', Can r s bad ((T.sort (· ≤ ·)).head?.elim (pure ()) fun h =>
      (fun _ => ()) <$> call (R := Net.Reply) (.act (.pass 0 (tagsFor (task φ T B) y h)))) z u () z u' ∧ u'.o = u.o ++ [e] ∧ e.told = out.told ∧
      ∀ j ∈ T, e.shares j = out.held.map (portion (task (C := ∅) φ T B) j (κ j).σ) := by
  obtain ⟨h, hh⟩ : ∃ h, (T.sort (· ≤ ·)).head? = some h := Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem ((mem_sort _).2 ne.choose_spec)))
  have hm : h ∈ T := (mem_sort _).1 (List.mem_of_mem_head? hh)
  obtain ⟨a, ha, pa⟩ := (lk.put h hm).run
  rw [show seatOf T h = 0 by obtain ⟨l, e⟩ := List.head?_eq_some_iff.1 hh; rw [seatOf, e, List.idxOf_cons_self]] at ha
  have run (j) (hj : j ∈ T) : ((sheet u.p).run (task φ T B, cs) j).bind (·.kept) = some (κ j) := by
    obtain ⟨b, hb, pb⟩ := (lk.put j hj).run
    rw [← pb.dg, ← pb.party, Moulin.Engine.Redraw.run_self ord.sane (List.mem_of_getElem? hb) (by rw [pb.dg]; exact long), Option.bind_some, pb.kept, pb.party]; rfl
  obtain ⟨e, he, told, sh⟩ : ∃ e, (sheet u.p).entry (rules r) s a = some e ∧ e.told = out.told ∧ ∀ j ∈ T, e.shares j = out.held.map (portion (task (C := ∅) φ T B) j (κ j).σ) := by
    simp only [World.entry, pa.kept, Sum.elim_inl, _root_.id, ho h hm, Option.bind_eq_bind, Option.bind_some, Option.pure_def, pa.dg]
    exact ⟨_, rfl, rfl, fun j hj => by dsimp only; rw [run j hj]; rfl⟩
  have un : a.dg.1.old ∪ a.dg.1.new = T := by rw [pa.dg]; exact union_empty _
  have g := go_pass (Φ := Φ) (r := r) (s := s) (o := u.o) (z := u.z) (D := u.D) (tags := tagsFor (task φ T B) y h) (un ▸ hS) ha
    (by simpa [Moulin.Engine.Run.Leads, Moulin.Engine.honest, pa.dg, pa.party, task, Task.old] using hh) (by rw [pa.kept]; rfl) (by rw [lk.passed]; nofun) he fun j hj => by
      rw [un, pa.party] at hj
      rw [pa.party, pa.dg, sent.tags hm hj rfl, (lk.put j (mem_of_mem_erase hj)).plain long (.inr rfl)]
  have does : Does r s (.pass 0 (tagsFor (task φ T B) y h)) u (some ()) ⟨u.D, { u.p with passed := 0 :: u.p.passed }, u.o ++ [e], u.z⟩ := does_of (g.bind (.pure _))
  refine ⟨e, ⟨u.D, { u.p with passed := 0 :: u.p.passed }, u.o ++ [e], u.z⟩, ?_, rfl, told, sh⟩
  rw [hh]
  refine .map (fun _ => ()) (.call (y := some (some ())) fun K k => ?_)
  obtain ⟨K', k', m⟩ := does K k
  refine ⟨K', k', mem_lawWith_seq.2 ⟨_, by rw [lawWith_call]; exact m, ?_⟩⟩
  dsimp only
  split
  · exact mem_lawWith_seq.2 ⟨((), _), by rw [lawWith_call]; exact (PMF.mem_support_pure_iff ..).2 rfl, mem_lawWith_pure.2 rfl⟩
  · exact mem_lawWith_pure.2 rfl
end Glaze.Game.Joined.OnEngine.Wire.Squares
