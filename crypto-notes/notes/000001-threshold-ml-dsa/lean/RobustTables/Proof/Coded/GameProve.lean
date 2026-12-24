import RobustTables.Proof.Coded.GameAnswer

/-! # Accounts on finite data: steps 1 to 3 in the game -/
noncomputable section
namespace RobustTables.Coded
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Checks Accounting holding only veil Mask)
open Adaptive.Records (Scheme)
set_option linter.unusedSectionVars false
namespace Sworn
open Firm Firm.Ledger
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}
section Via
variable {G : Checks} {W : G.Rg → Type} {Q Q' Dg : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (S : Sheets G W)
  (hash : ℕ → Dg → Part G → Prog Q R (Dg × G.Coins))
theorem talk_via (next : Talk G → Prog Q R (Part G)) (n d t) :
    (talk S hash next n d t).via g = talk S (fun r d e => (hash r d e).via g) (fun t => (next t).via g) n d t := by
  induction n generalizing d t with
  | zero => rfl
  | succ n ih => simp only [talk, via_bind, via_ite, via_pure, ih]
theorem prove_via (h st) : (prove S hash h st).via g = prove S (fun r d e => (hash r d e).via g) h st := by
  simp only [prove, via_ite, via_pure, talk_via]
end Via
variable (T t : Y.Streams C) (C' : Finset p.Party) (Q : ℕ) (key : Key) (s : X.State) (O : Oath Y C)
/-- The hash of the chain in the game on functions. -/
def chain (r : ℕ) (g : Y.Dg) (e : (Y.accounting C).Part) : Low Y C (Y.Dg × (Y.accounting C).Coins) := lift (extra (.inl (.step r g e)))
theorem left_prove (j st S h) : left T t (act (.prove j st S h)) = prove (G := (Y.accounting C).toChecks) S (fun r g e => chain r g e.mark)
    (fun c => ((h j c).1, (h j c).2 + maskAt (G := Y.accounting C) (holding p.f C) (t.1 j st) (S c).small j c)) st := by
  simp only [left, steps, act, own, via_call, real, via_bind, prove_via]
  rfl
theorem right_prove (j st S h) : right t (Ledger.act (.prove j st S h)) =
    Checks.prove (G := (Y.accounting C).toChecks) S chain (Accounting.masked t.1 j st S j (h j)) st := via_call ..
/-- The message of an honest prover in both games. -/
theorem both_prove (talks : Talks) (K : Y.Streams C) (j st) {S : Statement Y} (hS : Small (G := (Y.accounting C).toChecks) 16 S)
    (h : p.Party → (c : Ring) → X.WireOf c → Y.carrier c) :
    let x := left T t (act (.prove j st S fun l r => (h l r, maskAt (G := Y.accounting C) (holding p.f C)ᶜ (K.1 j st) (S r).small l r)))
    right t (Ledger.act (.prove j st S.read fun l => withKnown K j st S.read l (h l))) = Option.map Talk.read <$> x ∧
      Yields (fun r : Option (Said Y C) => ∀ y ∈ r, Talk.Short 16 y) x := by
  intro x
  obtain ⟨a₁, a₂⟩ := talks.2.1 (Y.accounting C).toChecks X.WireOf (fun _ u => u) S _ Y.Dg _ chain
    (fun r => (h j r, maskAt (G := Y.accounting C) (holding p.f C)ᶜ (K.1 j st) (S r).small j r +
      maskAt (G := Y.accounting C) (holding p.f C) (t.1 j st) (S r).small j r)) st 16 le_rfl hS
  have e : x = _ := left_prove T t j st S _
  rw [e, right_prove, withKnown_eq]
  refine ⟨.trans ?_ a₁, a₂⟩
  exact congrArg (Checks.prove (G := (Y.accounting C).toChecks) S.read chain · st) (masked_eq (G := Y.accounting C) (fun _ u => u) t.1 j st S j _)
/-- Both games give one reply and one record. -/
def Pairs (x : Low Y C (Option (Said Y C × Option Y.Γ.Sig) × Oath Y C)) (y : Low Y C (Option ((Y.accounting C).Talk × Option Y.Γ.Sig) × Y.Oath C)) : Prop :=
  ((fun r => (r.1, r.2.read T)) <$> x).Same ((fun r => (r.1.map (Prod.map (Talk.write 16) id), r.2)) <$> y) ∧ Yields (fun r => r.2.Good) x
section Pairs
variable {T} {α β : Type}
theorem Pairs.bind {u : Low Y C α} {v : Low Y C β} (φ : α → β) {P : α → Prop} {k k'} (e : v = φ <$> u) (hP : Yields P u) (h : ∀ a, P a → Pairs T (k a) (k' (φ a))) :
    Pairs T (u >>= k) (v >>= k') := by
  refine ⟨?_, hP.bind fun a ha => (h a ha).2⟩
  rw [e, bind_map_left, _root_.map_bind, _root_.map_bind]
  exact hP.right fun a ha => (h a ha).1
theorem Pairs.same {u v : Low Y C α} {k k'} (e : u = v) (h : ∀ a, Pairs T (k a) (k' a)) : Pairs T (u >>= k) (v >>= k') :=
  .bind id (by rw [e, id_map]) (.trivial _) fun a _ => h a
theorem Pairs.pure (talks : Talks) {O : Oath Y C} (good : O.Good) {r : Option (Said Y C × Option Y.Γ.Sig)} (hr : ∀ y ∈ r, Talk.Short 16 y.1) :
    Pairs T (pure (r, O)) (pure (r.map (Prod.map Talk.read id), O.read T)) :=
  ⟨.of_eq (by simp only [map_pure, write_read talks hr]), good⟩
end Pairs
/-- What follows the message. -/
theorem after_talk (talks : Talks) (good : O.Good) {S : Statement Y} (hS : S.tidy = S) (j c src st) (u : Option (Said Y C)) (hu : ∀ y ∈ u, Talk.Short 16 y) :
    Pairs T (left T t (do
      let r ← u.elim (pure none) fun u => do
        let sm : Y.Sm ← port ((truePorts key s).extra (.inl (.summary ⟨j, src, st, S, u, fun _ => [], fun _ => ([], 0)⟩)))
        (fun σ : Option Y.Γ.Sig => some (u, σ)) <$> service (.sign j (Y.code (.summary j sm)))
      pure (r, { O with proved := update O.proved j (update (O.proved j) c (some r)) }))) (right t (do
      let r ← (u.map Talk.read).elim (pure none) fun u => do
        let sm : Y.Sm ← Ledger.port ((Ledger.truePorts key s).extra (.inl (.summary ⟨j, src, st, S.read, u, fun _ => [], fun _ => (0, 0)⟩)))
        (fun σ : Option Y.Γ.Sig => some (u, σ)) <$> Ledger.service (.sign j (Y.code (.summary j sm)))
      pure (r, { O.read T with proved := update (O.read T).proved j (update ((O.read T).proved j) c (some r)) }))) := by
  have last (r : Option (Said Y C × Option Y.Γ.Sig)) (hr : ∀ y ∈ r, Talk.Short 16 y.1) := Pairs.pure (T := T) talks (good_note good j c hr) hr
  simp only [read_note] at last
  rcases u with _ | u
  · exact last none nofun
  have short := hu u rfl
  simp only [Option.map_some, Option.elim_some, left_bind, left_map, left_pure, left_port, right_bind, right_map, right_pure, right_port, bind_assoc, bind_map_left]
  refine .same ((port_summary T t key s _).trans (by rw [read_plain hS short j src st])) fun sm => .same (left_service T t _) fun σ => ?_
  exact last (some (u, σ)) fun y hy => by cases hy; exact short
theorem left_proving (talks : Talks) (stated : Stated) (ok : Y.Ok C) (good : O.Good) (j c) :
    Pairs T (left T t (proving C' (truePorts key s) s.1 O j c)) (right t (Ledger.proving C' (Ledger.truePorts key s) s.1 (O.read T) j c)) := by
  rcases O with ⟨_ | n, pr⟩
  · exact .pure talks good (r := none) nofun
  rcases e : pr j c with _ | r
  swap
  · simp only [proving, Ledger.proving, read_fixed, read_proved, e, Option.map_some, Option.elim_some, left_pure, right_pure]
    exact .pure talks good fun y hy => good j c y.1 y.2 (by rw [← Option.mem_def.1 hy]; exact e)
  simp only [proving, Ledger.proving, read_fixed, read_proved, e, Option.map_some, Option.elim_some, Option.map_none, Option.elim_none, left_ite, right_ite]
  split
  · exact .pure talks good (r := none) nofun
  obtain ⟨st₁, st₂⟩ := stated p X Y C _ _ (fun z => lift (V := Scheme.Call.Reply Y.Γ p.N) ((Ledger.truePorts (Y := Y) (C := C) key s).early z))
    (fun z => lift (V := Scheme.Call.Reply Y.Γ p.N) ((Ledger.truePorts (Y := Y) (C := C) key s).late z)) s.1 j c ok
  have l₁ := statement_via (Y := Y) (below T t) (truePorts key s).early (truePorts key s).late s.1 j c
  simp only [port_early, port_late] at l₁
  rw [left_bind, right_bind, left_port, right_port]
  refine .same (port_told ..) fun b => ?_
  rw [left_ite, right_ite]
  split
  swap
  · exact .pure talks good (r := none) nofun
  rw [left_bind, right_bind, left_port, right_port]
  refine .same (port_world ..) fun W => ?_
  rw [left_bind, right_bind, left_port, right_port, l₁]
  refine .bind Statement.read ((old_statement_via ..).trans st₁) st₂ fun S hS => ?_
  rw [left_bind, right_bind]
  refine .same ((left_port ..).trans ((port_name ..).trans (right_port ..).symm)) fun st => ?_
  rw [left_bind, left_port, masksAt_via _ (port_known T t key s), pure_bind, left_bind, right_bind]
  obtain ⟨a₁, a₂⟩ := both_prove T t talks (n.streams T) j st hS.2 (W.hand C' Y.away Y.toWords)
  exact .bind (Option.map Talk.read) a₁ a₂ fun u hu => after_talk T t key s ⟨some n, pr⟩ talks good hS.1 j c _ st u hu

theorem gameProve_of (talks : Talks) (stated : Stated) : GameProve := by
  rintro p X _ Y _ C C' Q key T t _ s O ok ⟨j, c, rfl⟩ good
  change OneCall T t C' Q key s O _
  obtain ⟨a, b⟩ := left_proving T t C' key s O talks stated ok good j c
  simp only [OneCall, host, deed, decoding]
  erw [serve_map, serve_go]
  simp only [Ledger.host, Ledger.deed, left_map, right_map, Functor.map_map]
  refine ⟨?_, .map b fun _ h => h⟩
  have := a.map fun r => (r.1, s, r.2)
  simp only [Functor.map_map] at this
  exact this
end Sworn
end RobustTables.Coded
