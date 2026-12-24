import Refine.Aggregate.Proof.Game
import Refine.Aggregate.Proof.Lazily
import Refine.Aggregate.Proof.Seeded

noncomputable section
namespace Refine.Aggregate
open Aeneas Aeneas.Std Classical Aggregate.Iop.Mod.Scheme Aggregate.Reader Aggregate.Reader.Mod Common
open Aggregate.Iop
open _root_.Aggregate Aggregate.Form
open Aggregate.Iop.KeyLists (Addr SName Salt Lst)

variable {F : Mod.Scheme.Fixed Nw} {b : Fips204.Bound} {U : ℕ} [Fintype (Slice U8)] [Fintype Block] {α : Type}

abbrev Seen := Slice U8 → Option Block
variable (F b U) in
abbrev Seeing := View (Built.form F b Built.onRequest) U
variable (F b U) in
abbrev Asked := (Built.form F b Built.onRequest).Call U
variable (F b) in
abbrev Salts := (Built.form F b Built.onRequest).List' → _root_.Aggregate.Closed (Built.form F b Built.onRequest).Salt

/-! ## The relay, with its fresh blocks from a table -/

def relayNext : (c : Asked F b U ⊕ Slice U8) → Seen → Two Call.Answer (fun _ => Block) c → Seen
  | .inl _, seen, _ => seen
  | .inr x, seen, y => (seen x).elim (Function.update seen x (some y)) fun _ => seen
def relayWith (draw : Slice U8 → Calling F b U Block) :
    (c : Asked F b U ⊕ Slice U8) → Seen → Calling F b U (Two Call.Answer (fun _ => Block) c)
  | .inl c, _ => call (Sum.inl (Sum.inl c))
  | .inr x, seen => (seen x).elim (draw x) pure

theorem relay_eq : relay (F := F) (b := b) (U := U) =
    stepping (relayWith fun x => sample (unif Block) >>= fresh x) relayNext := by
  funext c seen
  rcases c with c | x
  · exact (bind_pure_comp _ _).symm
  · simp only [relay, answer, stepping, relayWith, relayNext]
    cases seen x with
    | none => exact (bind_assoc (sample (unif Block)) (fresh x) _).symm
    | some y => rfl

theorem relay_ahead (p : Prog (Asked F b U ⊕ Slice U8) (Two Call.Answer fun _ => Block) α) (seen : Seen) :
    (p.serve relay seen).Same (sample (unif Sha) >>= fun r =>
      p.serve (stepping (relayWith fun x => fresh x (r x)) relayNext) seen) := by
  rw [relay_eq]
  refine (lazily (q := fun r : Sha => relayWith fun x => fresh x (r x)) (used := fun seen x => (seen x).isSome) ?_ ?_ p
    seen).trans (.of_eq (congrArg₂ (· >>= ·) (congrArg sample (unif_congr _ _ _ _)) rfl))
  · rintro (c | x) seen y k h
    · exact h
    · simp only [relayNext]
      cases e : seen x with
      | some _ => exact h
      | none =>
        simp only [Option.elim_none]
        by_cases c : k = x
        · simp [c]
        · rwa [Function.update_of_ne c]
  · rintro (c | x) seen
    · exact .inl fun _ => rfl
    · cases e : seen x with
      | some y => exact .inl fun _ => by simp only [relayWith, e, Option.elim_some]
      | none => exact .inr ⟨x, fresh x, by simp [e], by simp only [relayWith, e, Option.elim_none],
          fun _ => by simp only [relayWith, e, Option.elim_none], fun y => by simp [relayNext, e]⟩

/-! ## The honest parties, the table and G as one host, with its salts from a table -/

variable (sk : Fin U → (mldsa65 Fips204.real b).SK)
  (sign : Fin U → Common.Bytes → _root_.Aggregate.Closed (Option (mldsa65 Fips204.real b).Sig))
  (G : In → Val) (T : Addr → Digest.Stream)

def act (salt : Salts F b) : (c : (Asked F b U ⊕ Addr) ⊕ In) → Seeing F b U →
    _root_.Aggregate.Closed (Two (Two Call.Answer fun _ => Digest.Stream) (fun _ => Val) c × Seeing F b U)
  | .inl (.inl c), v => host sk sign salt c v
  | .inl (.inr β), v => pure (T β, v)
  | .inr x, v => pure (G x, v)

omit [Fintype (Slice U8)] [Fintype Block] in
theorem serve_act (salt) (p : Calling F b U α) (v : Seeing F b U) :
    ((p.via (Lazy.fromTable (F := Built.form F b Built.onRequest) T)).via (withHash G)).serve (host sk sign salt) v =
      p.serve (act sk sign G T salt) v := by
  induction p generalizing v with
  | ret a => rfl
  | draw l n ih => exact congrArg (Prog.draw l) (funext fun a => ih a v)
  | ask c n ih =>
    rcases c with (c | β) | x
    · exact congrArg (Prog.bind (host sk sign salt c v)) (funext fun r => ih r.1 r.2)
    · exact ih _ v
    · exact ih _ v

def saltFrom (S : SName → Salt) : Salts F b := Sum.elim (fun _ => sample (unif Salt)) fun z => pure (S z)
def actNext : (c : (Asked F b U ⊕ Addr) ⊕ In) → Seeing F b U →
    Two (Two Call.Answer fun _ => Digest.Stream) (fun _ => Val) c → Seeing F b U
  | .inl (.inl (.sign u m)), v, _ => { v with signed := (u, m) :: v.signed }
  | .inl (.inl (.corrupt u)), v, _ => { v with corrupt := u :: v.corrupt }
  | .inl (.inl (.register l)), v, s => (found v l).elim { v with lists := (l, s) :: v.lists } fun _ => v
  | .inl (.inr _), v, _ => v
  | .inr _, v, _ => v
def actWith (salt : Salts F b) : (c : (Asked F b U ⊕ Addr) ⊕ In) → Seeing F b U →
    _root_.Aggregate.Closed (Two (Two Call.Answer fun _ => Digest.Stream) (fun _ => Val) c)
  | .inl (.inl (.sign u m)), _ => sign u m
  | .inl (.inl (.corrupt u)), _ => pure (sk u)
  | .inl (.inl (.register l)), v => (found v l).elim (salt l) pure
  | .inl (.inr β), _ => pure (T β)
  | .inr x, _ => pure (G x)

omit [Fintype (Slice U8)] [Fintype Block] in
theorem act_eq (salt) : act (F := F) sk sign G T salt = stepping (actWith sk sign G T salt) actNext := by
  funext c v
  rcases c with ((⟨u, m⟩ | u | l) | β) | x
  · rfl
  · rfl
  · refine (host_register (F := Built.form F b Built.onRequest) sk sign salt l v).trans ?_
    simp only [stepping, actWith, actNext]
    cases found v l <;> rfl
  · rfl
  · rfl

omit [Fintype (Slice U8)] [Fintype Block] in
theorem act_ahead (p : Calling F b U α) (v : Seeing F b U) :
    (p.serve (act sk sign G T fun _ => sample (unif Salt)) v).Same
      (sample (unif (SName → Salt)) >>= fun S => p.serve (act sk sign G T (saltFrom S)) v) := by
  simp only [act_eq]
  refine (lazily (q := fun S : SName → Salt => actWith sk sign G T (saltFrom S))
    (used := fun v z => (found v (.inr z)).isSome) ?_ ?_ p v).trans
      (.of_eq (congrArg₂ (· >>= ·) (congrArg sample (unif_congr _ _ _ _)) rfl))
  · rintro (((⟨u, m⟩ | u | l) | β) | x) v y z h
    · exact h
    · exact h
    · simp only [actNext]
      cases found v l with
      | some _ => exact h
      | none =>
        refine (congrArg Option.isSome (found_cons v l (.inr z) y rfl)).trans ?_
        split
        exacts [rfl, h]
    · exact h
    · exact h
  · rintro (((⟨u, m⟩ | u | (l | z)) | β) | x) v
    · exact .inl fun _ => rfl
    · exact .inl fun _ => rfl
    · exact .inl fun _ => rfl
    · cases e : found v (.inr z) with
      | some s => exact .inl fun _ => by simp only [actWith, e]; rfl
      | none => exact .inr ⟨z, pure, by simp [e], by simp only [actWith, e]; exact (bind_pure _).symm,
          fun _ => by simp only [actWith, e]; rfl, fun y => by
            simp only [actNext, e]
            exact (congrArg Option.isSome ((found_cons v (.inr z) (.inr z) y rfl).trans (if_pos rfl))).trans rfl⟩
    · exact .inl fun _ => rfl
    · exact .inl fun _ => rfl

/-! ## With all tables drawn, the relay follows the game -/

variable (S : SName → Salt) (r : Sha)

def Salted (v : Seeing F b U) : Prop := ∀ z σ, (Sum.inr z, σ) ∈ v.lists → σ = S z

/-- The record v' of the reduction holds what the record v of the game holds. -/
structure Follows (seen : Seen) (v v' : Seeing F b U) : Prop where
  signed : v.signed = v'.signed
  corrupt : v.corrupt = v'.corrupt
  drawn : ∀ l σ, (Sum.inl l, σ) ∈ v.lists → (Sum.inl l, σ) ∈ v'.lists
  left : Salted S v
  right : Salted S v'
  known : ∀ x y, seen x = some y → y = patch G (seeded T S r) x
  named : ∀ z : SName, (seen (slice (saltFrame z.1))).isSome → (Sum.inr z, S z) ∈ v'.lists

omit [Fintype (Slice U8)] [Fintype Block] in
theorem host_hashed {v : Seeing F b U} (h : Salted S v) (z : SName) : ∃ l,
    host (F := Built.form F b Built.onRequest) sk sign (saltFrom S) (.register (.inr z)) v = pure (S z, { v with lists := l }) ∧
      (Sum.inr z, S z) ∈ l ∧ ∀ e, e ∈ l ↔ e = (Sum.inr z, S z) ∨ e ∈ v.lists := by
  have a := host_register (F := Built.form F b Built.onRequest) sk sign (saltFrom S) (.inr z) v
  cases e : found v (.inr z) with
  | none => exact ⟨_, by rw [e] at a; exact a, List.mem_cons_self, fun _ => List.mem_cons⟩
  | some σ =>
    have m : (Sum.inr z, σ) ∈ v.lists := found_mem e
    rw [h z σ m] at e m
    exact ⟨v.lists, by rw [e] at a; exact a, m, fun _ => ⟨.inr, fun c => c.elim (· ▸ m) id⟩⟩

omit [Fintype (Slice U8)] [Fintype Block] in
theorem Salted.more {v : Seeing F b U} (h : Salted S v) {z : SName}
    {l : List ((Built.form F b Built.onRequest).List' × (Built.form F b Built.onRequest).Salt)}
    (e : ∀ e, e ∈ l ↔ e = (Sum.inr z, S z) ∨ e ∈ v.lists) : Salted S ({ v with lists := l } : Seeing F b U) := fun z' σ m => by
  rcases (e _).1 m with c | c
  · obtain ⟨c₁, c₂⟩ := Prod.ext_iff.1 c
    exact c₂.trans (congrArg S (Sum.inr.inj c₁).symm)
  · exact h z' σ c

theorem fresh_act {v' : Seeing F b U} (h : Salted S v') (x : Slice U8) : ∃ l,
    (fresh x (r x)).serve (act sk sign G T (saltFrom S)) v' = pure (patch G (seeded T S r) x, { v' with lists := l }) ∧
      Salted S { v' with lists := l } ∧ (∀ e ∈ v'.lists, e ∈ l) ∧
      ∀ z : SName, x = slice (saltFrame z.1) → (Sum.inr z, S z) ∈ l := by
  unfold fresh
  cases e₁ : source x with
  | some z => exact ⟨_, by rw [patch_seeded_some e₁]; rfl, h, fun _ => id, fun z' c => by
      rw [c, source_salt] at e₁; cases e₁⟩
  | none =>
    rw [patch_seeded_none e₁]
    cases e₂ : streamAt x with
    | some z => exact ⟨_, by rw [seeded_stream e₂]; rfl, h, fun _ => id, fun z' c => by
        rw [c, streamAt_saltFrame] at e₂; cases e₂⟩
    | none =>
      cases e₃ : saltAt x with
      | none => exact ⟨_, by rw [seeded_other e₂ e₃]; rfl, h, fun _ => id, fun z' c => by
          rw [c, saltAt_salt] at e₃; cases e₃⟩
      | some z =>
        obtain ⟨l, e, m, a⟩ := host_hashed sk sign S h z
        refine ⟨l, ?_, Salted.more S h a, fun y c => (a y).2 (.inr c), fun z' c => ?_⟩
        · rw [seeded_salt e₂ e₃]
          show Prog.bind (host (F := Built.form F b Built.onRequest) sk sign (saltFrom S) (.register (.inr z)) v') _ = _
          rw [e]
          rfl
        · rw [c, saltAt_salt] at e₃
          exact Option.some.inj e₃ ▸ m

theorem answer_act {seen : Seen} {v v' : Seeing F b U} (h : Follows G T S r seen v v') (x : Slice U8) : ∃ seen' v'',
    (stepping (relayWith fun x => fresh x (r x)) relayNext (.inr x) seen).serve (act sk sign G T (saltFrom S)) v' =
      pure ((patch G (seeded T S r) x, seen'), v'') ∧ Follows G T S r seen' v v'' ∧ (seen' x).isSome := by
  simp only [stepping, relayWith, relayNext]
  cases e : seen x with
  | some y => exact ⟨seen, v', by rw [← h.known x y e]; rfl, h, by simp [e]⟩
  | none =>
    obtain ⟨l, e', s, more, named⟩ := fresh_act sk sign G T S r h.right x
    refine ⟨Function.update seen x (some (patch G (seeded T S r) x)), { v' with lists := l }, ?_,
      ⟨h.signed, h.corrupt, fun l σ m => more _ (h.drawn l σ m), h.left, s, fun x' y c => ?_, fun z c => ?_⟩, by simp⟩
    · simp only [Option.elim_none, serve_seq, e', pure_bind, serve_pure]
    · by_cases d : x' = x
      · subst d
        rw [Function.update_self] at c
        exact (Option.some.inj c).symm
      · exact h.known x' y (by rwa [Function.update_of_ne d] at c)
    · by_cases d : slice (saltFrame z.1) = x
      · exact named z d.symm
      · exact more _ (h.named z (by rwa [Function.update_of_ne d] at c))

theorem follows (p : Prog (Asked F b U ⊕ Slice U8) (Two Call.Answer fun _ => Block) α)
    (k : α → Seeing F b U → _root_.Aggregate.Closed Prop) (k' : α → Seen → Seeing F b U → _root_.Aggregate.Closed Prop)
    (hk : ∀ a seen v v', Follows G T S r seen v v' → (k a v).Below (k' a seen v')) {seen : Seen} {v v' : Seeing F b U}
    (h : Follows G T S r seen v v') :
    ((p.via (withHash (patch G (seeded T S r)))).serve (host sk sign (saltFrom S)) v >>= fun w => k w.1 w.2).Below
      ((p.serve (stepping (relayWith fun x => fresh x (r x)) relayNext) seen).serve (act sk sign G T (saltFrom S)) v' >>=
        fun w => k' w.1.1 w.1.2 w.2) := by
  induction p generalizing seen v v' with
  | ret a => exact hk a seen v v' h
  | draw l n ih => exact Prog.Below.right (sample l) fun a => ih a h
  | ask c n ih =>
    rcases c with c | x
    · have e : ∀ w, ((Prog.ask (.inl c) n).serve (stepping (relayWith fun x => fresh x (r x)) relayNext) seen).serve
          (act sk sign G T (saltFrom S)) w = host sk sign (saltFrom S) c w >>= fun y =>
            ((n y.1).serve (stepping (relayWith fun x => fresh x (r x)) relayNext) seen).serve
              (act sk sign G T (saltFrom S)) y.2 := fun _ => rfl
      have e' : ((Prog.ask (.inl c) n).via (withHash (patch G (seeded T S r)))).serve (host sk sign (saltFrom S)) v =
          host sk sign (saltFrom S) c v >>= fun y =>
            ((n y.1).via (withHash (patch G (seeded T S r)))).serve (host sk sign (saltFrom S)) y.2 := rfl
      rw [e, e', LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
      rcases c with ⟨u, m⟩ | u | (l | z)
      · simp only [host, LawfulMonad.bind_assoc, pure_bind]
        exact Prog.Below.right _ fun y => ih y
          ⟨congrArg (_ :: ·) h.signed, h.corrupt, h.drawn, h.left, h.right, h.known, h.named⟩
      · simp only [host, pure_bind]
        exact ih _ ⟨h.signed, congrArg (_ :: ·) h.corrupt, h.drawn, h.left, h.right, h.known, h.named⟩
      · have a (w : Seeing F b U) : host (F := Built.form F b Built.onRequest) sk sign (saltFrom S) (.register (.inl l)) w =
            sample (unif Salt) >>= fun s =>
            pure (s, { w with lists := (.inl l, s) :: w.lists }) := by
          have a := host_register (F := Built.form F b Built.onRequest) sk sign (saltFrom S) (.inl l) w
          rwa [show found w (.inl l) = none from if_neg Bool.false_ne_true] at a
        rw [a, a]
        refine Prog.Below.right (sample (unif Salt)) fun σ => ih σ ⟨h.signed, h.corrupt, fun l' σ' m => ?_, fun z σ' m => ?_, fun z σ' m => ?_,
          h.known, fun z c => List.mem_cons_of_mem _ (h.named z c)⟩
        · exact (List.mem_cons.1 m).elim (· ▸ List.mem_cons_self) fun c => List.mem_cons_of_mem _ (h.drawn _ _ c)
        · exact (List.mem_cons.1 m).elim (fun c => by cases c) (h.left z σ')
        · exact (List.mem_cons.1 m).elim (fun c => by cases c) (h.right z σ')
      · obtain ⟨l, a, -, m⟩ := host_hashed sk sign S h.left z
        obtain ⟨l', a', -, m'⟩ := host_hashed sk sign S h.right z
        rw [a, a']
        refine ih _ ⟨h.signed, h.corrupt, fun k σ c => ?_, Salted.more S h.left m, Salted.more S h.right m', h.known,
          fun z' c => (m' _).2 (.inr (h.named z' c))⟩
        exact ((m _).1 c).elim (fun d => by cases d) fun d => (m' _).2 (.inr (h.drawn _ _ d))
    · obtain ⟨seen', v'', e, h', -⟩ := answer_act sk sign G T S r h x
      have e' : ((Prog.ask (.inr x) n).serve (stepping (relayWith fun x => fresh x (r x)) relayNext) seen).serve
          (act sk sign G T (saltFrom S)) v' = ((n (patch G (seeded T S r) x)).serve
            (stepping (relayWith fun x => fresh x (r x)) relayNext) seen').serve (act sk sign G T (saltFrom S)) v'' := by
        show Prog.serve _ (stepping _ _ _ seen >>= _) v' = _
        rw [serve_seq, e, pure_bind]
      rw [e']
      exact ih _ h'

end Refine.Aggregate
