import Refine.MoulinHelpedSealed.Proof.OnlineBase
import Refine.MoulinHelpedSealed.Proof.ValuesAlike
/-! # Four rounds: the steps and the bytes of a sum -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here hashed)
open Refine.Helped.Short (ShortAt sentAs sizeAt placeAs picked Signer)
open Refine.Helped.Sign (chosen gvOf Asked pickAt muAt less Erased)
open Refine.MoulinHelpedSealed.Ev (tookLate)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
namespace Online
/-- The steps f, which give no batch. -/
def mute (f : PostCommit G Unit) : PostCommit G (Option ReadyBatch) := (fun _ => none) <$> f
variable {X : Tables} {pub H0 keep o p ts mu w s H r k}
/-- The steps read the sum alone, and the game answers their call as the code does. -/
theorem asked_mute (h : Helped.Short.Stands (G := G) X .live pub H0 keep o p ts mu w s H r k) {r₁ r₂ : Broadcast G} (e : r₁.sum = r₂.sum) (l₁ l₂) :
    Hop.eval X.ora (Sessions.asked (mute (k r₁ l₁))) = mute (Helped.Short.answered X (k r₂ l₂)) := by
  cases h with
  | one =>
    unfold Helped.Short.after1; rw [e]
    show Hop.eval X.ora (Sessions.answered (.offsets H0.l.task.row p.A mu (Helped.Short.digits p ts r₂.sum)) >>= fun y =>
      Sessions.asked (mute (Helped.Short.onPicks H0.l.task (placeAs .live H0) p ts r₂.sum y))) = mute (Helped.Short.onPicks _ _ _ _ _ _)
    rw [Hop.eval_bind, picks_eq]
    unfold Helped.Short.onPicks; split <;> rfl
  | two => unfold Helped.Short.after2; rw [e]; rfl
  | three => unfold Helped.Short.after3; rw [e]; rfl
/-- The run of four rounds has taken the sums X since its request. -/
structure SinceFast (c : Sessions.Phase G) (ts : List ℕ) (X : List (Broadcast G)) : Prop where
  (ne : ts ≠ []) (quiet : ∀ x ∈ X, x.request.1 = []) (past : ∃ msg rest, c.transcript.past = X ++ { request := (ts, msg), fast := true } :: rest)
variable {c : Sessions.Phase G} {Y : List (Broadcast G)}
theorem SinceFast.attempts (h : SinceFast c ts Y) : attemptsOf c = ts := by
  obtain ⟨msg, rest, e⟩ := h.past
  rw [attemptsOf, e, List.find?_append, List.find?_eq_none.2 fun x hx => by simp [h.quiet x hx]]
  simp [h.ne]
theorem SinceFast.took (h : SinceFast c ts Y) (y : Vals) {c' : Sessions.Phase G} (e : c'.transcript.past = { sum := y } :: c.transcript.past) :
    SinceFast c' ts ({ sum := y } :: Y) :=
  ⟨h.ne, by simpa using h.quiet, by obtain ⟨a, b, u⟩ := h.past; exact ⟨a, b, e.trans (congrArg (_ :: ·) u)⟩⟩
theorem SinceFast.link {m b} (h : SinceFast c ts Y) (hh : c.log.head? = some (m, b)) (j) :
    (linkOf (faceAt c) j).fields = (fastRounds c.transcript.task ts.length (liveAt m.step)).getD Y.length [] := by
  obtain ⟨msg, rest, e⟩ := h.past
  have ef : faceAt c = ⟨c.transcript.task, c.transcript.past, m.step, m.echo, m.lists, m.spread⟩ := by unfold faceAt; rw [hh]
  have d : (faceAt c).depth = Y.length := by
    rw [ef, Face.depth, e, List.findIdx_append, List.findIdx_eq_length.2 fun x hx => by simp [h.quiet x hx], if_neg (lt_irrefl _), List.findIdx_cons]
    simp [h.ne]
  have lt : Y.length < (faceAt c).past.length := by rw [ef, e]; simp
  have rq : ((faceAt c).past.getD Y.length {}).request.1 = ts := by rw [ef, e]; simp
  have nf : ((faceAt c).past.getD Y.length {}).fast = true := by rw [ef, e]; simp
  unfold linkOf
  dsimp only
  rw [d, if_pos lt, rq, nf, Link.fields, if_neg (by simpa using h.ne), ef]
  rfl
theorem face_step {m b} (hh : c.log.head? = some (m, b)) : (faceAt c).step = m.step ∧ (faceAt c).task = c.transcript.task := by unfold faceAt; rw [hh]; exact ⟨rfl, rfl⟩
/-- A reply under one field of sums is the sum in its form. -/
theorem cut_sum {l : Link G} {S M y q x} (hf : l.fields = [.sum S M]) (hS : S ≠ []) (hc : l.cut y q = some x) :
    pack M (unpack M y) = y ∧ (x.find fun | .sum _ f => some f | _ => none) = some (M, y) ∧ ∀ j, x.listed j = none := by
  obtain ⟨a, S, rfl⟩ := List.exists_cons_of_ne_nil hS
  simp only [Link.cut, hf, List.flatMap_cons, List.flatMap_nil, List.append_nil, Field.senders, Field.common, List.map_cons, List.cons_append, List.zip_cons_cons,
    List.zip_nil_right, List.map_nil, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨u, hu, v, -, rfl⟩ := hc
  simp only [cutBy, List.map_cons, List.map_nil, pieces, Nat.add_zero, List.flatten_cons, List.flatten_nil, List.append_nil, List.forall₂_cons] at hu
  split at hu
  swap; · cases hu
  rename_i z
  cases hu
  obtain ⟨z1, ⟨-, z2⟩, -⟩ := z
  rw [z1] at z2 ⊢
  exact ⟨z2.trans z1, rfl, fun j => by simp [Cut.listed]⟩
theorem span_formOf (n : ℕ × ℕ) : MoulinHelped.Form.span (Helped.Short.formOf n) = n := by
  obtain ⟨a, b⟩ := n
  cases a <;> cases b <;> simp [Helped.Short.formOf, MoulinHelped.Form.span, span, Prod.ext_iff]
theorem pack_both (n : ℕ × ℕ) (z : Vals) : pack [(false, n.1), (true, n.2)] z = pack (Helped.Short.formOf n) z := by
  rw [Helped.Short.pack_formOf]; simp [MoulinHelped.pack, skip, span]
theorem cut_unpacked {n : ℕ × ℕ} {y : Bytes} (h : pack (Helped.Short.formOf n) (unpack (Helped.Short.formOf n) y) = y) :
    cut n (unpack (Helped.Short.formOf n) y) = unpack (Helped.Short.formOf n) y := by
  have := Byte.unpack_pack (Helped.Short.formOf n) (unpack (Helped.Short.formOf n) y)
  rw [h, span_formOf] at this; exact this.symm
/-- The message under one field of sums. -/
theorem clear_sum (F : Fixed G V) {f : Face G} {S M} (hf : (linkOf f F.i).fields = [.sum S M]) (hi : F.i ∈ S) (y : Vals) (hr : f.task.receivers = ∅) :
    F.D.wire.clear f F.i { sum := y } 0 = pack M y := by
  show body _ _ _ _ = _
  unfold body
  rw [hf, (link_parts _ _).2, List.filter_cons_of_pos (by exact decide_eq_true hi), (link_parts _ _).1]
  simp [hr]
theorem message_sum {H : Here G} {S M} (hf : H.l.fields = [.sum S M]) (hi : H.l.party ∈ S) (hr : H.l.task.receivers = ∅) (b : Message G) :
    H.messageAt X b = pack M b.sum := by
  unfold Here.messageAt
  rw [hf, List.filter_cons_of_pos (by exact decide_eq_true hi)]
  simp [Here.tagsAt, Here.entryAt, hr]
theorem fast_fields {H0 : Here G} {ts : List ℕ} {live r : ℕ} (ne : ts ≠ []) (hs : H0.l.task.signers.Nonempty) (r4 : r < 4) (hl : r ≠ 0 → live ≠ 0) :
    (fastRounds H0.l.task ts.length live).getD r [] = [.sum (H0.l.task.signers.sort (· ≤ ·)) (Helped.Short.formOf (sizeAt H0 ts live r))] := by
  match r, r4, hl with
  | 0, _, _ => simp [fastRounds, sizeAt, Helped.Short.formOf, ne]
  | 1, _, hl | 2, _, hl | 3, _, hl => have := hl (by decide); simp [fastRounds, sizeAt, Helped.Short.formOf, this, hs.ne_empty]
theorem size_after (t : MoulinHelped.Task G) : Sealed.OnBytes.sizeOf t.afterCommit = Sealed.OnBytes.sizeOf t := by
  funext ts f; cases f <;> simp only [Sealed.OnBytes.sizeOf, after_signers]
theorem facts_after (t : MoulinHelped.Task G) : factsAt t.afterCommit = factsAt t := by
  have : t.afterCommit.row = t.row := by rcases t with _ | ⟨S, key, K, _ | k', w, T⟩ | _ <;> rfl
  funext ts f m y; cases f <;> simp only [factsAt, this]
end Online
end Refine.MoulinHelpedSealed
