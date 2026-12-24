import Consensus.Proof.Claimed
import Consensus.Proof.Start
import Consensus.Statement.Proved
import Aggregate.Proof.Extract
import Common.Tools.Calls
/-! A false claim that passed on an aggregate proof is a forgery of the aggregate. -/
noncomputable section
namespace Consensus.Proved
open Common Classical Claimed
open Aggregate (DigestScheme Form ProofSystem wp wp_each_update oracle_behind advantage_eq onTables)
open scoped ENNReal

theorem ex_eq_wp {α : Type} (p : Closed α) (f : α → ℝ≥0∞) : ex p f = wp p f := by
  induction p with
  | ret a => rfl
  | draw μ k ih => simp [ih]
  | ask x k ih => exact x.elim

/-! ## All keys drawn ahead -/
section ahead
variable (S : Suite) {n : ℕ} {α : Type}
/-- The store on keys that were drawn ahead. Its state counts the keys handed out. -/
def preset (ks : Fin n → Bytes × Bytes) : (c : KeyCall) → ℕ → Closed (Option Bytes × ℕ)
  | .draw, k => if h : k < n then pure (some (ks ⟨k, h⟩).1, k + 1) else pure (none, k)
  | .sign i m, k => if h : i < k ∧ i < n then (·, k) <$> sample (S.sign (ks ⟨i, h.2⟩).2 m) else pure (none, k)
  | .leak i, k => if h : i < k ∧ i < n then pure (some (ks ⟨i, h.2⟩).2, k) else pure (none, k)
  | .shown .., k => pure (none, k)
def merge (l : List (Bytes × Bytes)) (ks : Fin n → Bytes × Bytes) (i : Fin n) : Bytes × Bytes := l[i.val]?.getD (ks i)

theorem merge_update (l : List (Bytes × Bytes)) (h : l.length < n) (ks : Fin n → Bytes × Bytes) (k) :
    merge l (Function.update ks ⟨l.length, h⟩ k) = merge (l ++ [k]) ks := by
  funext i
  unfold merge
  rcases lt_trichotomy i.val l.length with a | a | a
  · rw [List.getElem?_append_left a, List.getElem?_eq_getElem a]; rfl
  · obtain rfl : i = ⟨l.length, h⟩ := Fin.ext a
    simp
  · rw [List.getElem?_eq_none a.le, List.getElem?_eq_none (by simp; omega), Function.update_of_ne]
    intro e; rw [e] at a; exact lt_irrefl _ a

theorem ex_preset (p : Keyed α) (l tr) (hl : l.length ≤ n) (f : α → ℝ≥0∞) :
    ex (p.serve (store S n) (l, tr)) (fun r => f r.1) = ex (each n fun _ => (sample S.keygen : Closed _)) fun ks =>
      ex (p.serve (preset S (merge l ks)) l.length) fun r => f r.1 := by
  induction p generalizing l tr with
  | ret a => simp
  | draw μ k ih => simp only [serve_draw, ex_draw, ih _ l tr hl, ex_tsum]
  | ask c k ih =>
    cases c with
    | draw =>
      simp only [serve_ask, store, preset]
      by_cases h : l.length < n
      · simp only [if_pos h, dif_pos h, map_eq, sample_eq, draw_bind, ret_bind, ex_draw, pure_eq]
        rw [ex_eq_wp (each n _), ← wp_each_update (.draw S.keygen .ret) ⟨l.length, h⟩]
        show _ = ∑' a, S.keygen a * wp (each n fun _ => (sample S.keygen : Closed _)) _
        refine tsum_congr fun a => congrArg _ ?_
        rw [ih _ (l ++ [a]) _ (by simp; omega), ex_eq_wp]
        refine congrArg _ (funext fun ks => ?_)
        have e : merge (l ++ [a]) ks ⟨l.length, h⟩ = a := by simp [merge]
        simp only [merge_update, e, List.length_append, List.length_singleton]
      · simp only [if_neg h, dif_neg h, pure_eq, ret_bind]
        exact ih _ l tr hl
    | sign i m =>
      simp only [serve_ask, store, preset]
      by_cases h : i < l.length
      · have h' : i < l.length ∧ i < n := ⟨h, by omega⟩
        have e : ∀ ks : Fin n → Bytes × Bytes, merge l ks ⟨i, h'.2⟩ = l[i] := fun ks => by
          simp [merge, List.getElem?_eq_getElem h]
        simp only [List.getElem?_eq_getElem h, dif_pos h', e, map_eq, sample_eq, draw_bind, ret_bind, ex_draw,
          ih _ l _ hl, ex_tsum]
      · simp only [List.getElem?_eq_none (not_lt.1 h), dif_neg (fun a : i < l.length ∧ i < n => h a.1), pure_eq, ret_bind]
        exact ih _ l tr hl
    | leak i =>
      simp only [serve_ask, store, preset]
      by_cases h : i < l.length
      · have h' : i < l.length ∧ i < n := ⟨h, by omega⟩
        have e : ∀ ks : Fin n → Bytes × Bytes, merge l ks ⟨i, h'.2⟩ = l[i] := fun ks => by
          simp [merge, List.getElem?_eq_getElem h]
        simp only [List.getElem?_eq_getElem h, dif_pos h', e, pure_eq, ret_bind, ih _ l _ hl]
      · simp only [List.getElem?_eq_none (not_lt.1 h), dif_neg (fun a : i < l.length ∧ i < n => h a.1), pure_eq, ret_bind]
        exact ih _ l tr hl
    | shown pk m sig =>
      simp only [serve_ask, store, preset, pure_eq, ret_bind]
      exact ih _ l _ hl
end ahead

/-! ## A verifier that draws nothing gives the same verdict again -/
section again
variable {St β Q : Type} {R : Q → Type} (P : ProofSystem St)
def Grows (t t' : P.In → Option P.Out) : Prop := ∀ x y, t x = some y → t' x = some y
theorem again (q : Prog P.In (fun _ => P.Out) β) (hq : NoDraw q) (t) :
    Leaves (fun r => Grows P t r.2 ∧ ∀ t', Grows P r.2 t' →
      (q.serve P.oracle t' : Prog Q R _) = .ret (r.1, t')) (q.serve P.oracle t : Closed _) := by
  induction q generalizing t with
  | ret a => exact ⟨fun _ _ h => h, fun _ _ => rfl⟩
  | draw μ k ih => exact hq.elim
  | ask x k ih =>
    have step : ∀ y u, u x = some y → Grows P t u → Leaves (fun r => Grows P t r.2 ∧ ∀ t', Grows P r.2 t' →
        ((Prog.ask x k).serve P.oracle t' : Prog Q R _) = .ret (r.1, t')) ((k y).serve P.oracle u : Closed _) := by
      intro y u hy hu
      refine leaves_mono (ih y (hq y) u) fun r hr => ⟨fun a b c => hr.1 a b (hu a b c), fun t' ht => ?_⟩
      have : t' x = some y := ht _ _ (hr.1 _ _ hy)
      simp only [serve_ask, ProofSystem.oracle, keeps, this, pure_eq, ret_bind]
      exact hr.2 t' ht
    simp only [serve_ask, ProofSystem.oracle, keeps]
    cases e : t x with
    | some y => exact step y t e fun _ _ h => h
    | none =>
      intro y
      refine step y _ (by simp) fun a b c => ?_
      have : a ≠ x := by rintro rfl; rw [e] at c; cases c
      simpa [this] using c
/-- Under two hosts a program that calls the hash alone runs as it runs alone. -/
theorem ex_oracle₂ {Q' σ τ : Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (g : (x : Q') → τ → Closed (R' x × τ)) (q : Prog P.In (fun _ => P.Out) β) (t) (s : σ) (u : τ) (f) :
    ex (((q.serve P.oracle t).serve h s).serve g u) f = ex (q.serve P.oracle t) fun r => f ((r, s), u) := by
  induction q generalizing t with
  | ret a => rfl
  | draw μ k ih => simp [ih]
  | ask x k ih =>
    simp only [serve_ask, serve_bind, ex_bind, ProofSystem.oracle, keeps]
    cases t x <;> simp [ih]
theorem serve_via (q : Prog P.In (fun _ => P.Out) β) (t) :
    (q.via (fun x => call (Sum.inr x)) : Prog (Q ⊕ P.In) (Two R fun _ => P.Out) β).serve
      (keeps fun _ => unif P.Out) t = q.serve P.oracle t := by
  induction q generalizing t with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b t)
  | ask x k ih => exact congrArg (Prog.bind _) (funext fun r => ih r.1 r.2)
end again


/-! ## The simulation -/
section sim
variable (G : Setting) {n : ℕ} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form (S G).scheme D}
  (ks : Fin n → Bytes × Bytes) (T : D.Table) (s₀ : F.Salt) (d : F.Sub × F.proof.Pf)

abbrev pubs (u : Fin n) : Bytes := (ks u).1
/-- The honest parties of the aggregate's game. -/
abbrev parties : (c : F.Call n) → F.View n → Closed (c.Answer × F.View n) :=
  Form.host (F := F) (fun u => (ks u).2) (fun u m => Aggregate.inside ((S G).scheme.sign (ks u).2 m))
    fun _ => sample (unif F.Salt)
abbrev ro : (c : F.Call n ⊕ F.proof.In) → Table G F →
    Prog (F.Call n) Form.Call.Answer (Two Form.Call.Answer (fun _ => F.proof.Out) c × Table G F) :=
  keeps fun _ => unif F.proof.Out

def Past (log : Moves) : Prop := ∃ c r early, (.inr c, r) :: early <:+ log ∧ Fresh G (pubs ks) early c
structure Rel (log : Moves) (k : ℕ) (v : F.View n) : Prop where
  keys : keys (view log) = (List.ofFn (pubs ks)).take k
  signed : ∀ u m, (u, m) ∈ v.signed →
    (∃ T j s g, Did (view log) (.vote u.val T j s g) ∧ m = message (S G) T j s) ∨ ¬ VoteShaped m
  corrupt : ∀ u ∈ v.corrupt, Did (view log) (.corrupt u.val)
  fresh : ¬ Past G ks log

variable {G ks}
theorem did_cons {log : Moves} {c : Call} (x) (h : Did (view log) c) : Did (view (x :: log)) c :=
  let ⟨r, hr⟩ := h; ⟨r, List.mem_cons_of_mem _ hr⟩
theorem did_head {log : Moves} (c : Call) (r) : Did (view ((.inl c, r) :: log)) c := ⟨r, List.mem_cons_self⟩
theorem past_cons {log : Moves} {x} (h : Past G ks (x :: log)) :
    (∃ c r, x = (.inr c, r) ∧ Fresh G (pubs ks) log c) ∨ Past G ks log := by
  obtain ⟨c, r, early, a, b⟩ := h
  rcases List.suffix_cons_iff.1 a with e | e
  · cases e; exact .inl ⟨c, r, rfl, b⟩
  · exact .inr ⟨c, r, early, e, b⟩
omit [Fintype Place] in
theorem Rel.not_broken {log k} {v : F.View n} (h : Rel G ks log k v) : ¬ Broken G log := by
  rintro ⟨c, r, early, a, j, hj, i, ⟨m, m1, m2⟩, b, e⟩
  rw [h.keys, List.getElem?_take] at m2
  split at m2
  · rw [List.getElem?_ofFn] at m2
    split at m2
    · rename_i lt
      exact h.fresh ⟨c, r, early, a, j, hj, m, ⟨i, lt⟩, m1, (Option.some.inj m2).symm, b, e⟩
    · cases m2
  · cases m2
omit [Fintype Place] in
/-- A call of the chain enters the log. -/
theorem Rel.cons {log k k'} {v v' : F.View n} (h : Rel G ks log k v) (c : Call) (r)
    (a : Consensus.keys (view ((.inl c, r) :: log)) = (List.ofFn (pubs ks)).take k')
    (b : ∀ u m, (u, m) ∈ v'.signed → (u, m) ∈ v.signed ∨
      (∃ T j s g, c = .vote u.val T j s g ∧ m = message (S G) T j s) ∨ ¬ VoteShaped m)
    (e : ∀ u ∈ v'.corrupt, u ∈ v.corrupt ∨ c = .corrupt u.val) : Rel G ks ((.inl c, r) :: log) k' v' := by
  refine ⟨a, fun u m hm => ?_, fun u hu => ?_, fun p => ?_⟩
  · rcases b u m hm with x | ⟨T, j, s, g, rfl, x⟩ | x
    · exact (h.signed u m x).imp_left fun ⟨T, j, s, g, y, z⟩ => ⟨T, j, s, g, did_cons _ y, z⟩
    · exact .inl ⟨T, j, s, g, did_head _ _, x⟩
    · exact .inr x
  · rcases e u hu with x | rfl
    · exact did_cons _ (h.corrupt u x)
    · exact did_head _ _
  · rcases past_cons p with ⟨_, _, x, _⟩ | x
    · cases x
    · exact h.fresh x

theorem serve_shown {Q σ : Type} {R : Q → Type} (h : (x : KeyCall) → σ → Prog Q R (Option Bytes × σ))
    (hh : ∀ a b c s, h (.shown a b c) s = .ret (none, s)) (l : List KeyCall)
    (hl : ∀ k ∈ l, ∃ a b c, k = .shown a b c) (s : σ) :
    (l.forM fun k => (fun _ => ()) <$> (call k : Keyed _)).serve h s = .ret ((), s) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    obtain ⟨a, b, c, rfl⟩ := hl k List.mem_cons_self
    have := ih fun k hk => hl k (List.mem_cons_of_mem _ hk)
    show (h (.shown a b c) s).bind _ = _
    rw [hh]; exact this

theorem keys_same {log : Moves} {c : Call} {r} (h : c ≠ .draw ∨ r = none) :
    Consensus.keys (view ((.inl c, r) :: log)) = Consensus.keys (view log) := by
  rcases h with h | rfl
  · cases c <;> first | exact absurd rfl h | rfl
  · cases c <;> rfl

omit [Fintype Place] in
theorem chain_step (c : Call) {log k} {v : F.View n} (t : Table G F) (h : Rel G ks log k v) (Φ Ψ)
    (hΦ : ∀ r log' k' v', Rel G ks log' k' v' → v'.lists = v.lists → Φ ((r, log'), k') ≤ Ψ ((((r, log'), k'), t), v')) :
    ex ((Claimed.answer G (.inl c) log).serve (preset (S G) ks) k) Φ ≤
      ex ((((Claimed.answer G (.inl c) log).serve (relay G (pubs ks)) k).serve (ro G) t).serve (parties G ks) v) Ψ := by
  unfold Claimed.answer
  split
  swap
  · exact hΦ _ _ _ _ h rfl
  rename_i ok
  have sh : ∀ k ∈ c.shows G, ∃ a b c, k = .shown a b c := (Consensus.front G).shown c
  simp only [bind_eq, serve_bind]
  rw [serve_shown _ (fun _ _ _ _ => rfl) _ sh, serve_shown _ (fun _ _ _ _ => rfl) _ sh]
  simp only [ret_bind, serve_ret, pure_eq]
  have quiet : ∀ r, (c ≠ .draw ∨ r = none) → Rel G ks ((.inl c, r) :: log) k v := fun r a =>
    h.cons c r ((keys_same a).trans h.keys) (fun _ _ x => .inl x) fun _ x => .inl x
  have signs : ∀ i m, (∀ u : Fin n, u.val = i →
      (∃ T j s g, c = .vote u.val T j s g ∧ m = message (S G) T j s) ∨ ¬ VoteShaped m) → c ≠ .draw →
      ex (((call (KeyCall.sign i m) : Keyed _).serve (preset (S G) ks) k).bind fun r =>
        .ret ((r.1, (.inl c, r.1) :: log), r.2)) Φ ≤
      ex (((((call (KeyCall.sign i m) : Keyed _).serve (relay G (pubs ks)) k).serve (ro G) t).serve
        (parties G ks) v).bind fun r => .ret ((((r.1.1.1, (.inl c, r.1.1.1) :: log), r.1.1.2), r.1.2), r.2)) Ψ := by
    intro i m hm hc
    simp only [call_eq, serve_ask, preset, relay]
    split
    · rename_i a
      simp only [map_eq, sample_eq, draw_bind, ret_bind, serve_ret, ex_draw, ex_ret]
      refine ENNReal.tsum_le_tsum fun r => ?_
      gcongr
      refine hΦ _ _ _ _ (h.cons c r ((keys_same (.inl hc)).trans h.keys) (fun u m' x => ?_) fun _ x => .inl x) rfl
      rcases List.mem_cons.1 x with e | e
      · cases e; exact .inr (hm _ rfl)
      · exact .inl e
    · exact hΦ _ _ _ _ (quiet none (.inr rfl)) rfl
  cases c with
  | draw =>
    simp only [Call.act, call_eq, serve_ask, preset, relay]
    split
    · rename_i a
      refine hΦ _ _ _ _ (h.cons .draw _ ?_ (fun _ _ x => .inl x) fun _ x => .inl x) rfl
      have : Consensus.keys (view ((.inl .draw, some (ks ⟨k, a⟩).1) :: log)) = Consensus.keys (view log) ++ [(ks ⟨k, a⟩).1] := by
        simp [Consensus.keys, view, Move.read]
      rw [this, h.keys, List.take_add_one, List.getElem?_ofFn, dif_pos a]; rfl
    · exact hΦ _ _ _ _ (quiet none (.inr rfl)) rfl
  | vote i T' j s g =>
    exact signs i (message (S G) T' j s) (fun u e => .inl ⟨T', j, s, g, by rw [e], rfl⟩) (by simp)
  | other i m =>
    exact signs i m (fun u e => .inr ok.2) (by simp)
  | corrupt i =>
    simp only [Call.act, call_eq, serve_ask, preset, relay]
    split
    · refine hΦ _ _ _ _ (h.cons _ _ ((keys_same (.inl (by simp))).trans h.keys) (fun _ _ x => .inl x) fun u x => ?_) rfl
      rcases List.mem_cons.1 x with e | e
      · subst e; exact .inr rfl
      · exact .inl e
    · exact hΦ _ _ _ _ (quiet none (.inr rfl)) rfl
  | _ => exact hΦ _ _ _ _ (quiet none (.inr rfl)) rfl


variable (G ks)
/-- The chance that the output of the reduction wins, from its last state. -/
def outcome (w : Watch G (F := F)) (t : Table G F) (v : F.View n) : ℝ≥0∞ :=
  let o := w.found.getD d
  ex (((F.proof.verify (F.stmt T s₀ o.1) o.2).serve F.proof.oracle t).serve (parties G ks) v) fun r =>
    ind (∃ u e, Form.Run.Forges (⟨o.1, r.1.1 ∧ F.admitted T r.2.lists o.1,
      F.proof.extract r.1.2 (F.stmt T s₀ o.1) o.2, r.2⟩ : F.Run n) (pubs ks) u e)
def real (p : Prog (Ask G F) Ask.Reply Unit) (s : Lists G F × Table G F) (log : Moves) (k : ℕ) : ℝ≥0∞ :=
  ex (((p.serve (client G T s₀) s).serve (Claimed.answer G) log).serve (preset (S G) ks) k) fun r => ind (Broken G r.1.2)
def played (p : Prog (Ask G F) Ask.Reply Unit) (w : Watch G (F := F)) (t : Table G F) (v : F.View n) : ℝ≥0∞ :=
  ex (((p.serve (watch G T s₀ (pubs ks)) w).serve (ro G) t).serve (parties G ks) v) fun r =>
    outcome G ks T s₀ d r.1.1.2 r.1.2 r.2
def Won (w : Watch G (F := F)) (t : Table G F) (v : F.View n) : Prop := ∃ o π, w.found = some (o, π) ∧
  (∃ ok : Prop, ok ∧ ((F.proof.verify (F.stmt T s₀ o) π).serve F.proof.oracle t :
    Prog (F.Call n) Form.Call.Answer _) = .ret (ok, t)) ∧
  F.admitted T v.lists o ∧ ∃ u e, e ∈ F.asserts o ∧ e.1 = pubs ks u ∧ u ∉ v.corrupt ∧ (u, e.2) ∉ v.signed

variable {G ks T s₀ d}
omit [Fintype Place] in
theorem won_one {w t} {v : F.View n} (h : Won G ks T s₀ w t v) (p) : played G ks T s₀ d p w t v = 1 := by
  obtain ⟨o, π, a, ⟨ok, b, c⟩, e, u, x, f⟩ := h
  unfold played
  induction p with
  | ret _ =>
    simp only [serve_ret, ex_ret, outcome, a, Option.getD_some, c]
    exact ind_true ⟨u, x, ⟨b, e⟩, f⟩
  | draw μ k ih => simp [ih]
  | ask y k ih =>
    have : watch G T s₀ (pubs ks) y w = .ret (y.idle, w) := by simp [watch, a]
    simp only [serve_ask, this, ret_bind, ih]
omit [Fintype Place] in
theorem real_le_one (p s log k) : real G ks T s₀ (F := F) p s log k ≤ 1 := ex_le_const fun _ => ind_le_one _

omit [Fintype Place] in
theorem real_le (hV : ∀ x π, NoDraw (F.proof.verify x π)) (p : Prog (Ask G F) Ask.Reply Unit) (t log k)
    (v : F.View n) (h : Rel G ks log k v) :
    real G ks T s₀ p (v.lists, t) log k ≤ played G ks T s₀ d p ⟨v.lists, log, k, none⟩ t v := by
  induction p generalizing t log k v with
  | ret _ => exact (ind_false h.not_broken).le.trans (by simp)
  | draw μ f ih => exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b t log k v h
  | ask x f ih =>
    unfold real played
    simp only [serve_ask, serve_bind, ex_bind]
    cases x with
    | chain c =>
      simp only [client, watch, Option.isSome_none, Bool.false_eq_true, if_false, map_eq, call_eq, ask_bind, ret_bind,
        serve_ask, serve_ret, serve_bind, ex_bind, ex_ret]
      refine chain_step c t h _ _ fun r log' k' v' a b => ?_
      have := ih r t log' k' v' a
      rw [b] at this
      exact this
    | register l =>
      simp only [client, watch, Option.isSome_none, Bool.false_eq_true, if_false]
      cases e : known G v.lists l with
      | some s => exact ih s t log k v h
      | none =>
        have e' : parties G ks (.register l) v =
            .draw (unif F.Salt) fun s => .ret (s, { v with lists := (l, s) :: v.lists }) := by
          have e2 : (if F.hashed l then v.lists.lookup l else none) = none := e
          simp only [parties, Form.host, e2]; rfl
        show _ ≤ ex ((parties G ks (.register l) v).bind fun r => .ret
          (((r.1, (⟨(l, r.1) :: v.lists, log, k, none⟩ : Watch G (F := F))), t), r.2)) _
        rw [e']
        refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _
        exact ih s t log k { v with lists := (l, s) :: v.lists } ⟨h.keys, h.signed, h.corrupt, h.fresh⟩
    | hash y =>
      simp only [client, watch, Option.isSome_none, Bool.false_eq_true, if_false, map_eq, call_eq, ask_bind, ret_bind,
        serve_ask, serve_ret, ProofSystem.oracle, keeps]
      cases t y with
      | some z => exact ih z t log k v h
      | none => exact ENNReal.tsum_le_tsum fun z => by gcongr; exact ih z _ log k v h
    | submit c o π =>
      simp only [client, watch, Option.isSome_none, Bool.false_eq_true, if_false, bind_eq, pure_eq, serve_bind, ex_bind,
        serve_via, ex_oracle₂, serve_ret, ex_ret]
      rw [ex_eq_wp (Prog.serve (parties G ks) _ _), oracle_behind, ← ex_eq_wp]
      refine ex_le_of_leaves (again (Q := F.Call n) (R := Form.Call.Answer) F.proof _ (hV _ _) t) ?_
      rintro ⟨ok, t'⟩ ⟨-, rep⟩
      by_cases a : ok ∧ F.admitted T v.lists o ∧ Covers G c o
      swap
      · simp only [if_neg a, if_neg fun x : _ ∧ Claimed.Allowed G log (.inr c) => a x.1]
        exact ih () t' log k v h
      by_cases b : Claimed.Allowed G log (.inr c)
      swap
      · simp only [if_pos a, if_neg fun x : _ ∧ Claimed.Allowed G log (.inr c) => b x.2, map_eq, call_eq, ask_bind,
          ret_bind, serve_ask, Claimed.answer, if_neg b]
        exact ih () t' log k v h
      simp only [if_pos a, if_pos (And.intro a b), map_eq, call_eq, ask_bind, ret_bind, serve_ask, Claimed.answer,
        if_pos b]
      by_cases e : Fresh G (pubs ks) log c
      · rw [if_pos e]
        refine (real_le_one (f ()) _ _ _).trans (won_one ?_ (f ())).ge
        obtain ⟨j, hj, m, u, m1, m2, m3, m4⟩ := e
        refine ⟨o, π, rfl, ⟨ok, a.1, rep t' fun _ _ x => x⟩, a.2.1, u, _, a.2.2 j hj m m1, m2,
          fun x => m3 (h.corrupt u x), fun x => ?_⟩
        rcases h.signed _ _ x with ⟨T', j', s, g, y, z⟩ | y
        · exact m4 T' j' s g y z.symm
        · exact y (message_shaped ..)
      · rw [if_neg e]
        refine ih () t' _ k v ⟨h.keys, fun u m x => (h.signed u m x).imp_left ?_, fun u x => did_cons _ (h.corrupt u x),
          fun x => ?_⟩
        · exact fun ⟨T, j, s, g, y, z⟩ => ⟨T, j, s, g, did_cons _ y, z⟩
        · rcases past_cons x with ⟨_, _, y, z⟩ | y
          · cases y; exact e z
          · exact h.fresh y

end sim

theorem broken_le (G : Setting) (n : ℕ) {Place : Type} [Fintype Place] {D : DigestScheme Place}
    {F : Form (S G).scheme D} (d : F.Sub × F.proof.Pf) (A : Adversary G F) (hV : ∀ x π, NoDraw (F.proof.verify x π)) :
    chance (Broken G <$> Claimed.play G n (behind G A)) ≤ Form.advantage (aggregateForger G n d A).machine := by
  rw [chance_map, advantage_eq]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (Aggregate.onTables_le_one _ _ fun _ _ _ _ => Aggregate.ind_le_one _)) ?_
  have e : (ex (Claimed.play G n (behind G A)) fun a => ind (Broken G a)) =
      ex ((Claimed.run G (behind G A)).serve (store (S G) n) ([], [])) fun r => ind (Broken G r.1) := ex_bind _ _ _
  rw [e, ex_preset (S G) _ [] [] (Nat.zero_le _) fun a => ind (Broken G a), onTables, ← ex_eq_wp]
  refine ex_mono _ fun ks => ?_
  show ex (Prog.serve (preset (S G) ks) _ 0) _ ≤ _
  simp only [Claimed.run, behind, map_eq, bind_eq, sample_eq, draw_bind, ret_bind, serve_draw, ex_draw]
  refine ENNReal.tsum_le_tsum fun T => mul_le_mul_right (ENNReal.tsum_le_tsum fun s₀ => mul_le_mul_right ?_ _) _
  have := real_le (ks := ks) (T := T) (s₀ := s₀) (d := d) hV (A T s₀) (fun _ => none) [] 0 ⟨[], [], []⟩
    ⟨by simp [Consensus.keys, view], by simp, by simp, by rintro ⟨_, _, _, a, _⟩; simp at a⟩
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · simp only [real, serve_bind, ex_bind, serve_ret, ex_ret]
  · rw [← ex_eq_wp]
    simp only [played, outcome, Form.play, Form.Adversary.machine, aggregateForger, map_eq, bind_eq, pure_eq, serve_bind,
      ex_bind, serve_ret, ex_ret]
    rfl

theorem safety_proved : Safety := fun G n _ _ _ _ d A hL hV =>
  (safety_claimed G n (behind G A) hL).trans (add_le_add le_rfl (broken_le G n d A hV))

theorem start_proved : StartSafety := fun G n _ _ _ _ d A hL hV =>
  (bound_claimed G n (behind G A)
    (fun log => ∃ z x y, From log z x ∧ From log z y ∧ ¬ Above G log x y ∧ ¬ Above G log y x)
    fun _ hS hC hA ⟨_, _, _, hx, hy, a, b⟩ =>
      (LineZ.cmp hS hC hA hL (hx.line hS hC hA hL) (hy.line hS hC hA hL)).elim a b).trans
    (add_le_add le_rfl (broken_le G n d A hV))

/-! ## Counts of calls -/
section counts
variable {G : Setting} {n : ℕ} {Place : Type} {D : DigestScheme Place} {F : Form (S G).scheme D} (pk : Fin n → Bytes)
theorem relay_calls (o : F.Call n ⊕ F.proof.In → Bool) (ho : ∀ u, o (.inl (.corrupt u)) = false) (w : ℕ)
    (hw : ∀ u m, (o (.inl (.sign u m))).toNat ≤ w) (c : KeyCall) (k : ℕ) :
    (relay G pk c k).Calls o (w * (c matches .sign ..).toNat) := by
  cases c <;> simp only [relay]
  · split <;> trivial
  · split
    · exact ((Prog.Calls.call _).mono (by simpa using hw _ _)).map
    · trivial
  · split
    · exact (Prog.Calls.call_zero (ho _) _).map
    · trivial
  · trivial
theorem answer_calls (c : Call) (log : Moves) : (Claimed.answer G (.inl c) log).Calls (· matches .sign ..) 1 := by
  unfold Claimed.answer
  split
  swap
  · trivial
  have sh : ∀ l : List KeyCall, (∀ k ∈ l, ∃ a b c, k = .shown a b c) →
      (l.forM fun k => (fun _ => ()) <$> (call k : Keyed _)).Calls (· matches .sign ..) 0 := by
    intro l hl
    induction l with
    | nil => trivial
    | cons k l ih =>
      obtain ⟨a, b, c, rfl⟩ := hl k List.mem_cons_self
      exact ⟨le_rfl, fun _ => ih fun k hk => hl k (List.mem_cons_of_mem _ hk)⟩
  refine Prog.Calls.bind_le (sh _ ((Consensus.front G).shown c)) (b := 1) (fun _ => ?_) le_rfl
  refine Prog.Calls.bind_le (a := 1) (b := 0) ?_ (fun _ => trivial) le_rfl
  cases c <;> first | exact Prog.Calls.call_one _ | trivial
end counts

theorem few_calls : FewCalls := by
  intro G n Place _ D F d A a b c m
  refine ⟨fun ha hb hc pk T s => ?_, fun hm pk T s => ?_⟩
  · have := Prog.Calls.serve_sum (o' := (·.isRight)) (Finset.univ : Finset Bool)
      (fun i (x : Ask G F) => if i then x matches .hash _ else x matches .submit ..) (fun i => if i then 1 else c)
      (h := watch G T s pk) (fun x w => ?_) (p := A T s) (m := fun i => if i then a else b)
      (fun i _ => by cases i; exacts [hb T s, ha T s]) ⟨[], [], 0, none⟩
    · exact (this.mono (by simp)).map
    · unfold watch
      split
      · trivial
      cases x with
      | chain c' =>
        exact ((Prog.Calls.serve (relay_calls pk _ (fun _ => rfl) 0 fun _ _ => le_rfl) (answer_calls c' _) _).mono
          (by simp)).map
      | register l =>
        dsimp only
        split
        · trivial
        · exact (Prog.Calls.call_zero rfl _).map
      | hash y => exact ((Prog.Calls.call_one _).mono (by simp)).map
      | submit c' o π =>
        refine Prog.Calls.bind_le (b := 0) (Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) (hc _ _))
          (fun _ => trivial) (by simp)
  · have := Prog.Calls.serve (o' := (· matches .inl (.sign ..))) (k := 1) (h := watch G T s pk) (fun x w => ?_)
      (hm T s) ⟨[], [], 0, none⟩
    · exact (this.mono (by simp)).map
    · unfold watch
      split
      · trivial
      cases x with
      | chain c' =>
        exact ((Prog.Calls.serve (relay_calls pk _ (fun _ => rfl) 1 fun _ _ => le_rfl) (answer_calls c' _) _).mono
          (by simp)).map
      | register l =>
        dsimp only
        split
        · trivial
        · exact (Prog.Calls.call_zero rfl _).map
      | hash y => exact (Prog.Calls.call_zero rfl _).map
      | submit c' o π =>
        refine Prog.Calls.bind_le (b := 0) (Prog.Calls.via (o := fun _ => false) (k := 0)
          (fun _ => Prog.Calls.call_zero rfl _) (Prog.Calls.none _ 0)) (fun _ => trivial) (by simp)

end Consensus.Proved
