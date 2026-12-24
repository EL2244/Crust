import Nunatak.Engine.Keygen.Statement.Wire
import Common.Tools.Calls
import Common.Tools.Prog
/-! # Records read off raw bytes

The byte game under `readBy rd F` is the byte game under `F` with the adversary `through rd`. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Function Common Nunatak.Protocol
variable {G : FieldQ} {κ : Kem} {Yr Yb X α : Type} {RX : X → Type} {L : ℕ}

theorem serve_cast {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} (f : σ → τ) (e : ∀ x s, h' x (f s) = (fun y => (y.1, f y.2)) <$> h x s)
    (p : Prog Q R α) (s : σ) : p.serve h' (f s) = (fun y => (y.1, f y.2)) <$> p.serve h s := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, e, bind_map_left, map_bind, ih]
/-- The run with empty tables, for the other type of records. -/
def recast (r : Run G κ (Yr × Link L)) : Run G κ (Yb × Link L) :=
  ⟨r.roles, r.coins, r.party, r.key, r.sent, fun _ => none, fun _ _ => none⟩

variable [Fintype Yr] [Nonempty Yr] [Fintype Yb] [Nonempty Yb] (rd : Yr → Yb) (C : Code G L) (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Tag) (F : Str32 → Name → (Yr × Link L) × KRec G) (c : Party) (expandA : Rho → Mat)
theorem answer_read (r : Run G κ (Yr × Link L)) (i : Party) (q : Prog (PCall G κ) PCall.Reply α) (T : Tables G (Yr × Link L)) :
    q.serve (answer (readBy rd F) c (.real : Mode G κ _ X RX) (recast r) i) (fun _ => none, fun _ _ => none) =
      (fun y => (y.1, fun _ => none, fun _ _ => none)) <$> q.serve (answer F c (.real : Mode G κ _ X RX) r i) T := by
  refine serve_cast (fun _ => (fun _ => none, fun _ _ => none)) (fun x T => ?_) q T
  cases x with
  | oracle x => simp only [answer, Functor.map_map]
  | derive p ss s => simp only [answer]; split <;> rfl
  | seed p k s => simp only [answer]; split <;> rfl
  | keypair j => rfl
  | encaps j ek => simp only [answer]; split <;> rfl
  | decaps j ct => simp only [answer]; split <;> rfl
theorem link_read (r : Run G κ (Yr × Link L)) (i : Party) (n : ℕ) (j w : Party) (q : LProg G L α) (T : Tables G (Yr × Link L)) :
    q.serve (linkHost Mac (readBy rd F) c (.real : Mode G κ _ X RX) .byRecord (recast r) i n j w) (fun _ => none, fun _ _ => none) =
      (fun y => (y.1, fun _ => none, fun _ _ => none)) <$> q.serve (linkHost Mac F c (.real : Mode G κ _ X RX) .byRecord r i n j w) T := by
  refine serve_cast (fun _ => (fun _ => none, fun _ _ => none)) (fun x T => ?_) q T
  rcases x with y | y | b
  iterate 2 simp only [linkHost, ite_self, linkAt]; split <;> rfl
  exact answer_read rd F c r i _ T
theorem deliver_read (r : Run G κ (Yr × Link L)) (i : Party) (bad : Option (Msg G κ)) (honest : Bool) (xs : Party → Option Bytes) :
    deliver C nm Mac (readBy rd F) c expandA (.real : Mode G κ _ X RX) .byRecord (recast r) i bad honest xs =
      (fun y => (y.1, recast y.2)) <$> deliver C nm Mac F c expandA (.real : Mode G κ _ X RX) .byRecord r i bad honest xs := by
  have rc : receive C nm Mac (readBy rd F) c (.real : Mode G κ _ X RX) .byRecord (recast r) i bad honest xs =
      (fun y => (y.1, recast y.2)) <$> receive C nm Mac F c (.real : Mode G κ _ X RX) .byRecord r i bad honest xs := by
    unfold receive
    show (if (r.party i).stage ≤ 2 then _ else _) = _
    dsimp only
    split
    · rfl
    rw [show (recast r : Run G κ (Yb × Link L)).tables = (fun _ => none, fun _ _ => none) from rfl, link_read rd Mac F c r i _ _ _ _ r.tables]
    simp only [bind_map_left, map_bind]
    refine bind_congr fun a => ?_
    rw [link_read rd Mac F c r i _ _ _ _ a.2]
    simp only [bind_map_left]
    rfl
  have sd (r : Run G κ (Yr × Link L)) (n : ℕ) (out : Outbox G κ) :
      send C nm Mac (readBy rd F) c (.real : Mode G κ _ X RX) .byRecord (recast r) i n out =
        (fun y => (y.1, recast y.2)) <$> send C nm Mac F c (.real : Mode G κ _ X RX) .byRecord r i n out := by
    unfold send
    dsimp only
    rw [show (recast r : Run G κ (Yb × Link L)).tables = (fun _ => none, fun _ _ => none) from rfl, link_read rd Mac F c r i _ _ _ _ r.tables]
    simp only [bind_map_left, map_bind]
    refine bind_congr fun a => ?_
    rw [link_read rd Mac F c r i _ _ _ _ a.2]
    simp only [bind_map_left]
    rfl
  unfold deliver
  simp only [rc, bind_map_left, map_bind]
  refine bind_congr ?_
  rintro ⟨_ | ib, r'⟩
  · rfl
  simp only [Option.elim_some, runStep]
  rw [show (recast r' : Run G κ (Yb × Link L)).tables = (fun _ => none, fun _ _ => none) from rfl]
  erw [answer_read rd F c r' i _ r'.tables]
  simp only [bind_map_left]
  refine bind_congr ?_
  rintro ⟨_ | x, T⟩
  · rfl
  simp only [Option.elim_some, Functor.map_map]
  erw [sd (Run.after { r' with tables := T } i (r.party i).stage (some x)), Functor.map_map]
  rfl
theorem real_read (B : Adversary G κ Yb) : realPr C nm Mac (readBy rd F) c expandA B = realPr C nm Mac F c expandA (through rd B) := by
  unfold realPr chance play through
  rw [serve_via, show ([] : List (Run G κ (Yb × Link L))) = List.map recast ([] : List (Run G κ (Yr × Link L))) from rfl,
    serve_cast (List.map recast) ?_ B, Functor.map_map]
  rintro (x | ρ | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) s <;> simp only [serve_call, serve_map, host, Keygen.host]
  · rw [Functor.map_map]
  · simp only [Run.draw, map_bind, bind_assoc, pure_bind, map_pure, List.map_append]; rfl
  · rw [List.getElem?_map]
    rcases s[k]? with _ | r
    · rfl
    show (if i = c ∨ (r.party i).done then _ else _) = _
    dsimp only
    split
    · rfl
    rw [deliver_read, Functor.map_map, Functor.map_map]
    simp only [List.map_set]
  · rw [List.getElem?_map]; cases s[k]? <;> rfl
  · rw [List.getElem?_map]
    rcases e : s[k]? with _ | r
    · rfl
    show _ <$> (if i = c ∨ p = i ∨ (r.party i).kept.isNone then _ else _) = _
    dsimp only
    split_ifs
    · rfl
    · simp only [Mode.real, valsRec, pure_bind, map_pure, List.map_set]; rfl
    · rfl
  · rw [List.getElem?_map]; cases s[k]? <;> rfl
omit [Fintype Yr] [Nonempty Yr] [Fintype Yb] [Nonempty Yb] in
theorem through_calls {B : Adversary G κ Yb} {o : Call G κ ⊕ Ask G κ Yb → Bool} {o' : Call G κ ⊕ Ask G κ Yr → Bool} {m : ℕ}
    (h : B.Calls o m) (h₀ : ∀ x, o' (.inl x) = o (.inl x)) (h₁ : ∀ ρ, o' (.inr (.start ρ)) = o (.inr (.start ρ)))
    (h₂ : ∀ k i b h xs, o' (.inr (.deliver k i b h xs)) = o (.inr (.deliver k i b h xs)))
    (h₃ : ∀ k i, o' (.inr (.share k i)) = false) (h₄ : ∀ k i p x, o' (.inr (.batch k i p x)) = false)
    (h₅ : ∀ k i, o' (.inr (.link k i)) = false) : (through rd B).Calls o' m := by
  rw [← one_mul m]
  refine Prog.Calls.via ?_ h
  rintro (x | ρ | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩)
  exacts [(Prog.Calls.call _).mono (by rw [h₀, one_mul]), (Prog.Calls.call _).mono (by rw [h₁, one_mul]),
    (Prog.Calls.call _).mono (by rw [h₂, one_mul]), .call_zero (h₃ ..) _, .map (.call_zero (h₄ ..) _), .call_zero (h₅ ..) _]

theorem read_of (h : Realizes) : RealizesRead := by
  intro G κ Yr Yb _ _ _ _ rd L C nm Mac F expandA c B n d q hE hn hd hq
  rw [real_read]
  refine h G κ Yr L C nm Mac F expandA c _ n d q hE ?_ ?_ ?_
  exacts [through_calls rd hn (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl,
    through_calls rd hd (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl,
    through_calls rd hq (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl]

end Nunatak.Engine.Keygen.Wire
