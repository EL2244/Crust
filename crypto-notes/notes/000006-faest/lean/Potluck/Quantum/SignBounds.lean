import Potluck.Quantum.SignWorld
/-! Query counts of the forgers built from a forger. -/
namespace Faest.Quantum.Sign
open Prog hiding pure bind
open Single.Detach (body q3 Det Other det_body det_digest det_finish det_preSign det_verify)
open Ctx (tg hasTag)
variable {C : Ctx} {d : Nat} {α : Type}

variable {A : C.QPreForger} {B : Run C d} {q q3 qs qp : Nat} (strong : Bool) (k : C.Key) (pk : PK C.P)

theorem randomised_count {P : C.PreQ → Bool} {P' n} (hP : ∀ msg ρ ρ', P (.sign msg ρ) = P (.sign msg ρ'))
    (h : (A.run pk).AtMost P P' n) : ((randomised C A).run pk).AtMost P P' n := by
  refine QProg.AtMost.lift (fun q => ?_) h
  cases q with
  | sign msg ρ => exact Ctx.AtMost.bind0 (atMost_bits _ _) fun ρ' => hP msg ρ' ρ ▸ atMost_ask (S := C.PreSig) (.sign msg ρ')
  | ro x => exact atMost_ask (S := C.PreSig) _
  | pre => exact atMost_ask (S := C.PreSig) _
  | fin j msg => exact atMost_ask (S := C.PreSig) _

theorem randomised_bounded (hA : C.QPreBounded A q qs qp) : C.QPreBounded (randomised C A) q qs qp := fun pk =>
  ⟨fun t => randomised_count pk (fun _ _ _ => rfl) ((hA pk).1 t), randomised_count pk (fun _ _ _ => rfl) (hA pk).2.1,
    randomised_count pk (fun _ _ _ => rfl) (hA pk).2.2⟩

theorem remembered_count {P P' n} (h : (A.run pk).AtMost P P' n) : ((remembered C A).run pk).AtMost P P' n := by
  refine (QProg.atMost_simulate (c := 0) (n₂ := 0) (fun q s => ?_) h (QProg.atMost_false _ _) []).map _
  cases q with
  | sign msg ρ =>
    simp only [again]; split
    · trivial
    · exact (atMost_ask (S := C.PreSig) _).map _
  | ro x => exact (atMost_ask (S := C.PreSig) _).map _
  | pre => exact (atMost_ask (S := C.PreSig) _).map _
  | fin j msg => exact (atMost_ask (S := C.PreSig) _).map _

theorem remembered_bounded (hA : C.QPreBounded A q qs qp) : C.QPreBounded (remembered C A) q qs qp := fun pk =>
  ⟨fun t => remembered_count pk ((hA pk).1 t), remembered_count pk (hA pk).2.1, remembered_count pk (hA pk).2.2⟩

theorem remembered_seeks (h : Seeks C A q3) : Seeks C (remembered C A) q3 := fun pk => remembered_count pk (h pk)

theorem again_once (B : QProg C.PreSig C.P.M d α) (tb : Memo C) {l} (h : ∀ x ∈ l, tb.lookup x ≠ none) :
    Once ((B.simulate (again C) (fun _ _ => none) tb).bind (.pure ·.1)) l := by
  induction B generalizing tb l with
  | pure a => trivial
  | unif _ k ih => exact fun i => ih i tb h
  | gate U _ k ih => exact ih tb h
  | measure b k ih => exact fun r => ih r tb h
  | qquery x put _ k ih => exact ih tb h
  | query q k ih =>
    cases q with
    | ro x => exact fun r => ih r tb h
    | pre => exact fun r => ih r tb h
    | fin j msg => exact fun r => ih r tb h
    | sign msg ρ =>
      simp only [QProg.simulate, again]
      cases e : tb.lookup (msg, ρ) with
      | some σ => exact ih σ tb h
      | none =>
        refine ⟨fun m => h _ m e, fun r => ih r _ fun x hx => ?_⟩
        by_cases c : x = (msg, ρ)
        · subst c; simp
        · rw [H3.lk_ne c]; exact h x ((List.mem_cons.1 hx).resolve_left c)

theorem remembered_once (A : C.QPreForger) : Once ((remembered C A).run pk) [] := again_once _ [] nofun

open Ctx in
theorem preSign_count (t key r iv) : (C.preSign key pk r iv).AtMost (hasTag t) (Count.costPre C t) := by
  unfold preSign label Count.costPre
  simp only [bind_eq, pure_eq]
  refine (atMost_hash ..).bind fun _ => (atMost_hash ..).bind fun _ =>
    (atMost_uhash _).bind fun _ => Prog.AtMost.bind ?_ fun _ => Prog.AtMost.bind ?_ fun _ =>
    (atMost_hash ..).bind fun _ => (atMost_hash ..).map _
  · exact (atMost_hashComs _).mono (by simp [length_leaves'])
  · refine (atMost_mapList fun _ _ => (atMost_hash ..).bind fun _ => (atMost_hash ..).map _).mono ?_
    simp [length_labels']

open Ctx in
theorem forge_count (h1 : C.P.tau + 1 ≤ 2 ^ 32) (h2 : 2 * C.P.nmult ≤ 2 ^ 32) (t len key) : (forge C pk len key).AtMost (hasTag t) (2 ^ 32) := by
  unfold forge finish challenge
  generalize 2 ^ 32 = n at *
  refine ((atMost_hash ..).bind fun _ => (preSign_count ..).bind fun _ => ((Count.grind_count ..).map _).map _).mono ?_
  cases t <;> simp [Count.costPre, tg] <;> omega

open Ctx in
theorem sign_count (t msg ρ) : (C.sign' k pk msg ρ).AtMost (hasTag t)
    (tg .H20 t + (tg .H3 t + (tg .H7 t + (Count.costPre C t + 2 ^ 32 * tg .H23 t)))) := by
  unfold sign' finish challenge
  generalize 2 ^ 32 = n
  exact (atMost_hash ..).bind fun _ => (atMost_hash ..).bind fun _ => (atMost_hash ..).bind fun _ =>
    (preSign_count ..).bind fun _ => (Count.grind_count ..).map _

theorem via_none {P : C.PreQ → Bool} (h : ∀ x, P (.ro x) = false) (p : Prog C.O α) : (viaRO C p).AtMost P 0 :=
  via_count (V := fun _ => false) h (Ctx.atMost_false _ _)

theorem read_count {P P' c} (f : Fin d → C.Key) (n) {g : Bits → QProg C.PreSig C.P.M d α} (h : ∀ l, (g l).AtMost P P' c) :
    (readBits C f n g).AtMost P P' c := by
  induction n generalizing g with
  | zero => exact h _
  | succ n ih => exact fun b => ih fun _ => h _

theorem hasKey_iff {pk : PK C.P} {q} : hasKey C pk q = true ↔ q.tag = .H3 ∧ C.validKey pk (keyIn C q) = true := by simp [hasKey]

theorem watch_count {P P' n c} (hf : ∀ len key, (viaRO C (forge C pk len key)).AtMost P c)
    (hP : ∀ q : Query, q.tag = .H3 → P' ⟨.H3, []⟩ = P' q) {B : Run C d} (h : B.AtMost P P' n) (len) :
    (watch C pk B len).AtMost P P' (n + c) := by
  have dec : ∀ (b : Bool) n, (b = true → 1 ≤ n) → (b = true → 1 ≤ n + c) ∧ (if b = true then n - 1 else n) + c ≤ if b = true then n + c - 1 else n + c := by
    intro b n; cases b <;> simp; omega
  induction B generalizing n len with
  | pure a => trivial
  | unif _ k ih => exact fun i => ih i (h i) len
  | gate U _ k ih => exact ih h len
  | measure b k ih => exact fun r => ih r (h r) len
  | query q k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_query.1 h
    rw [watch]; split
    · exact QProg.atMost_ofProg ((hf ..).mono (by omega))
    · exact QProg.atMost_query.2 ⟨(dec _ _ a).1, fun r => (ih r (b r) _).mono (dec _ _ a).2⟩
  | qquery x put _ k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_qquery.1 h
    intro r; cases r
    · refine QProg.atMost_qquery.2 ?_
      rw [show QProg.touches P' (fun w => if hasKey C pk (x w) then ⟨.H3, []⟩ else x w) = QProg.touches P' x from
        congrArg (List.any _) (funext fun w => by dsimp only; split; exact hP _ (hasKey_iff.1 ‹_›).1; rfl)]
      exact ⟨(dec _ _ a).1, (ih b _).mono (dec _ _ a).2⟩
    · exact read_count _ _ fun _ => QProg.atMost_ofProg ((hf ..).mono (by omega))

theorem watched_bounded (h1 : C.P.tau + 1 ≤ 2 ^ 32) (h2 : 2 * C.P.nmult ≤ 2 ^ 32) (hA : C.QPreBounded A q qs qp) :
    C.QPreBounded (watched C A) (q + 2 ^ 32) qs qp := fun pk =>
  ⟨fun t => watch_count pk (fun _ _ => via_count (fun _ => rfl) (forge_count pk h1 h2 t ..)) (fun x e => by simp only [e]) ((hA pk).1 t) 0,
   watch_count pk (c := 0) (fun _ _ => via_none (fun _ => rfl) _) (fun _ _ => rfl) (hA pk).2.1 0,
   watch_count pk (c := 0) (fun _ _ => via_none (fun _ => rfl) _) (fun _ _ => rfl) (hA pk).2.2 0⟩

theorem via_once (p : Prog C.O α) (l) : Once (QProg.ofProg (viaRO C p) : QProg _ C.P.M d α) l := by
  induction p with
  | pure a => trivial
  | unif n k ih => exact ih
  | query q k ih => exact ih

theorem read_once (f : Fin d → C.Key) (n) {g : Bits → QProg C.PreSig C.P.M d α} {l} (h : ∀ x, Once (g x) l) :
    Once (readBits C f n g) l := by
  induction n generalizing g with
  | zero => exact h _
  | succ n ih => exact fun b => ih fun _ => h _

theorem watch_once {l} (h : Once B l) (len) : Once (watch C pk B len) l := by
  induction B generalizing l len with
  | pure a => trivial
  | unif _ k ih => exact fun i => ih i (h i) len
  | gate U _ k ih => exact ih h len
  | measure b k ih => exact fun r => ih r (h r) len
  | query q k ih =>
    rw [watch]; split
    · exact via_once ..
    · cases q with
      | sign msg ρ => exact ⟨h.1, fun r => ih r (h.2 r) _⟩
      | ro x => exact fun r => ih r (h r) _
      | pre => exact fun r => ih r (h r) _
      | fin j msg => exact fun r => ih r (h r) _
  | qquery x put _ k ih =>
    intro r; cases r
    · exact ih h len
    · exact read_once _ _ fun _ => via_once ..

theorem without_count {P : C.PreQ → Bool} {P' : Query → Bool} {p : C.PreQ → Bool} {c n} (h1 : ∀ x, P (.ro x) = p (.ro x))
    (h3 : ∀ j msg, P (.fin j msg) = false) (h4 : (if P .pre then 1 else 0) ≤ c)
    (hn : (A.run pk).AtMost p P' n) (hs : (A.run pk).AtMost Ctx.PreQ.isSign (fun _ => false) qs) :
    ((withoutSign C qp A).run pk).AtMost P P' (qp * c + (n + c * qs)) := by
  have fin : ∀ j msg, (ask (S := C.PreSig) (.fin j msg)).AtMost P 0 := fun j msg => (atMost_ask _).mono (by simp [h3])
  have pre : (ask (S := C.PreSig) .pre).AtMost P c := (atMost_ask _).mono h4
  refine (QProg.atMost_ofProg (atMost_vec pre qp)).bind fun pubs => (QProg.atMost_simulate (fun q b => ?_) hn hs _).map _
  cases q with
  | ro x => rw [← h1]; exact (atMost_ask (S := C.PreSig) _).map _
  | pre => trivial
  | fin j msg =>
    simp only [viaPre]; split
    · exact ((fin ..).map _).mono (Nat.zero_le _)
    · trivial
  | sign msg ρ => exact (pre.bind (m := 0) fun _ => (fin ..).map _).mono (Nat.le_add_left ..)

theorem without_bounded (hA : C.QPreBounded A q qs qp) : C.QPreBounded (withoutSign C qp A) q 0 (qp + qs) := fun pk =>
  ⟨fun t => (without_count pk (c := 0) (fun _ => rfl) (fun _ _ => rfl) (Nat.le_refl _) ((hA pk).1 t) (hA pk).2.1).mono (by omega),
   (without_count pk (c := 0) (n := 0) (P := Ctx.PreQ.isSign) (p := fun _ => false) (fun _ => rfl) (fun _ _ => rfl) (Nat.le_refl _)
    (QProg.atMost_false _ 0) (hA pk).2.1).mono (by omega),
   (without_count pk (c := 1) (n := 0) (P := Ctx.PreQ.isPre) (p := fun _ => false) (fun _ => rfl) (fun _ _ => rfl) (Nat.le_refl _)
    (QProg.atMost_false _ 0) (hA pk).2.1).mono (by omega)⟩

theorem signer_count {P : C.PreQ → Bool} {P' : Query → Bool} {p : C.PreQ → Bool} {c n} (h1 : ∀ x, P (.ro x) = p (.ro x))
    (h2 : P .pre = p .pre) (h3 : ∀ j msg, P (.fin j msg) = p (.fin j msg)) (h4 : ∀ msg ρ, (viaRO C (C.sign' k pk msg ρ)).AtMost P c)
    (hn : (A.run pk).AtMost p P' n) (hs : (A.run pk).AtMost Ctx.PreQ.isSign (fun _ => false) qs) :
    ((withSigner C strong A k).run pk).AtMost P P' (n + c * qs) := by
  refine (QProg.atMost_simulate (fun q b => ?_) hn hs _).map _
  cases q with
  | ro x => rw [← h1]; exact (atMost_ask (S := C.PreSig) _).map _
  | pre => rw [← h2]; exact (atMost_ask (S := C.PreSig) _).map _
  | fin j msg => rw [← h3]; exact (atMost_ask (S := C.PreSig) _).map _
  | sign msg ρ => exact ((h4 msg ρ).map _).mono (Nat.le_add_left ..)

theorem signer_bounded (h1 : C.P.tau + 1 ≤ 2 ^ 32) (h2 : 2 * C.P.nmult ≤ 2 ^ 32) (hA : C.QPreBounded A q qs qp) :
    C.QPreBounded (withSigner C strong A k) (q + 2 ^ 32 * qs) 0 qp := fun pk =>
  ⟨fun t => signer_count strong k pk (fun _ => rfl) rfl (fun _ _ => rfl) (fun msg ρ => via_count (fun _ => rfl)
      ((sign_count k pk t msg ρ).mono (by
        generalize 2 ^ 32 = n at *
        cases t <;> simp [Count.costPre, tg] <;> omega))) ((hA pk).1 t) (hA pk).2.1,
   (signer_count strong k pk (c := 0) (n := 0) (P := Ctx.PreQ.isSign) (p := fun _ => false) (fun _ => rfl) rfl (fun _ _ => rfl)
    (fun _ _ => via_none (fun _ => rfl) _) (QProg.atMost_false _ 0) (hA pk).2.1).mono (by omega),
   (signer_count strong k pk (c := 0) (fun _ => rfl) rfl (fun _ _ => rfl)
    (fun _ _ => via_none (fun _ => rfl) _) (hA pk).2.2 (hA pk).2.1).mono (by omega)⟩

end Faest.Quantum.Sign
