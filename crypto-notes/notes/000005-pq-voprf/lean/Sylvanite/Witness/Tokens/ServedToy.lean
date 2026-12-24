import Sylvanite.Proof.Impl.Tokens.Served
import Sylvanite.Spec.Tokens.Shipped
import Sylvanite.Witness.Tokens.ForgeToy
/-! The forging game in the form of the claim (Spec/Tokens/Served.lean, with tables for other keys) is won against an
interface that accepts every output; each clause of the winning conditions decides some ledger; and the finder of
collisions loses where no collision is shown. -/
open Aeneas Aeneas.Std sylvanite_tokens ENNReal
namespace Sylvanite.Impl.Tok.Toy
set_option maxRecDepth 8000
open Sylvanite.Tok Sylvanite.Tok.Engine Sylvanite.Tok.Served
open Sylvanite.Comp hiding pure
open Final hiding Bytes
open Final.Model

theorem response_le : (List.replicate k₀.response (0#u8 : U8)).length ≤ Usize.max := by
  have : k₀.response < 2 ^ 20 := by decide
  simp; scalar_tac

/-- The calls of `weak` as a Rust interface. -/
def weakI : sylvanite_core.scheme.Scheme Unit Unit Unit Unit Unit where
  validate _ _ _ := .ok (.Err .InvalidKey)
  shorten _ _ := .ok (.Err .InvalidKey)
  from_short _ _ _ := .ok (.Err .InvalidKey)
  blind_coins _ := .ok 0#usize
  blind _ _ _ _ := .ok (.Err .InvalidKey)
  finalize _ s _ := .ok (.Err .Verify, s)
  generate_coins _ := .ok 0#usize
  generate _ _ := .fail .panic
  load _ _ := .fail .panic
  secret_ref _ := .fail .panic
  secret_bytes _ := .fail .panic
  evaluation_key _ := .fail .panic
  blind_evaluate _ _ _ := .ok (.Ok (.from _ response_le))
  evaluator _ _ := .fail .panic
  eval_ref _ := .fail .panic
  evaluate _ _ _ := .fail .panic
  verify _ _ _ _ := .ok true

def hold : Holding weak Unit Unit := ⟨id, some⟩
abbrev none₀ : ∀ _ : Empty, Unit := fun _ => ()
noncomputable abbrev N₀ : Model Empty fun _ => Unit := fixed none₀

def weakRuns : Runs weakI 3#u8 weak none₀ where
  ck _ _ := False
  st _ _ _ := False
  sk _ _ := True
  ev _ _ := True
  validate _ _ := ⟨_, rfl, fun o h => by cases (PMF.mem_support_pure_iff ..).1 h; exact .none⟩
  stored _ _ := ⟨_, rfl, fun o h => by cases (PMF.mem_support_pure_iff ..).1 h; exact .none⟩
  blind _ _ _ _ := nofun
  finalize _ _ _ _ := nofun
  answer _ _ _ _ _ := ⟨_, rfl, nofun, fun o h => by
    cases (PMF.mem_support_pure_iff ..).1 h; simp [okOf, bytesV]⟩
  verify _ _ _ _ _ _ := ⟨_, rfl, fun o h => by cases (PMF.mem_support_pure_iff ..).1 h; rfl⟩

abbrev Move := SQ (Unit ⊕ Table) (Unit ⊕ Bool)
abbrev Player := N₀.Adv Move (SQ.Ans Unit) Unit

noncomputable def startS (B : Player) : Player := do
  let _ ← call (RG := SQ.Ans Unit) (.srv (.key none))
  let _ ← call (RG := SQ.Ans Unit) (.restart 0 boot)
  B

variable {𝒪 : Bytes → Block} [Hashing 𝒪]

noncomputable def spendS (na now : U64) : Player := do
  let _ ← call (RG := SQ.Ans Unit) (.redeem (site na) field now [] fun _ => .inr false)

noncomputable abbrev game (A : Player) : PMF Tok.Ledger :=
  Served.ledger (withTables weakI) hold.left k₀ .tables (fun _ => 0) A

omit [Hashing 𝒪] in
theorem usable (na used P) : Usable k₀ [some (bytesV ref8)] [entry na] used P := by
  intro i e h _ o
  obtain rfl : entry na = e := by rcases i with _ | i <;> simp_all
  simp [Ledger.owner, entry, k₀_value] at o

theorem relay_spend (na now) : wrap (relay k₀ .tables) (spendS na now) [some (bytesV ref8)] =
    (·, [some (bytesV ref8)]) <$> spend na now := by
  have v : (Foreign.tables (Sk := Unit) (E := Unit)).verdict (site na) field now (fun _ => .inr false) = false := by
    simp only [Foreign.tables]; split
    · cases val (origin.first_named ..) <;> rfl
    · rfl
  simp only [spendS, spend, wrap_bind, Model.wrap_call, relay]
  erw [if_neg (not_not.2 (usable na _ _)), v]
  simp [wrap]; rfl

theorem game_start (B : Player) : game (startS B) = N₀.init.bind fun m =>
    ((wrap (tokenServers weak k₀ fun _ => 0) (Prod.fst <$> wrap (relay k₀ .tables) B [some (bytesV ref8)]) led₁).run
      (srvH weak N₀) (srv₁ m)).map (·.1.2) := by
  have fx : N₀.Fixed none₀ := fun q => q.elim
  have : Store.empty.restart boot = some st₀ := by
    simp [Store.restart, Store.empty, boot, spent.new, val_ok, Disk.loadAll, st₀, Disk.crash]
  rw [game, Served.joined (code := 3#u8) fx ⟨Served.runsLeft weakRuns, Served.left_runs fun _ _ _ _ _ => ⟨trivial, (), rfl, trivial⟩⟩ _
    Served.tables_true, Tok.ledger, real_eq]
  congr 1; funext m
  simp only [relayed, startS, wrap_bind, Model.wrap_call, relay, wrap_map, map_bind, run_map, run_bind, bind_map_left,
    tokenServers, run_ask' srv_key, PMF.pure_bind, this, pure_def, run_pure, PMF.map_comp]
  rfl

/-- A token that nobody issued is accepted. -/
theorem served_forged : Pr (game (startS (spendS 100#u64 1#u64))) (fun s => s.panicked = false ∧ s.Over k₀) = 1 := by
  obtain ⟨st₁, -, h, -⟩ := two_inserts
  obtain ⟨b, a, ch, e⟩ := run_redeem (M₀ := N₀) (na := 100#u64) (now := 1#u64) (by simp) led₁ rfl
    (st := st₁) (by simpa [led₁] using h)
  rw [game_start, relay_spend, pr_bind_ex, ex_congr _ (g := fun _ => 1), ex_const]
  intro m _
  obtain ⟨b1, b2, b3, e⟩ := e m
  simp only [Functor.map_map, id_map', spend, wrap, call, sim_bind, sim_ask, run_bind, e, PMF.pure_bind, sim_pure, pure_def, run_pure,
    PMF.pure_map, pr_eq_ex, ex_pure]
  refine if_pos ⟨rfl, .inl ⟨0, [], ?_⟩⟩
  simp [Ledger.honest, b1, b2, b3, led₁, List.pwFilter]

variable (z : Bytes) (hz : z.length = k₀.minRequest)

def postS : Move := .issue (.from [entry 100#u64] (by simp; scalar_tac)) (.new _) 0#u8 (.from _ (body_len z hz)) 1#u64
  (fun _ => .inr fun _ _ => .Err .Fault) true

omit [Hashing 𝒪] in
theorem foreign_none (other l n) : foreign k₀ (.tables (Sk := Unit) (E := Unit)) [some (bytesV ref8)] [entry 100#u64] other l n = (none, false) ∨
    ∃ r i, l.reverse[n]? = some (r, some i) ∧ i.val ≠ 0 := by
  unfold foreign
  split
  · rename_i r i e
    by_cases h : i.val = 0
    · simp [h, Ledger.owner, entry, k₀_value]
    · exact .inr ⟨r, i, e, h⟩
  · exact .inl rfl

/-- A request is answered with status 200, its token is accepted, and nothing is won. -/
theorem served_issued : Pr (game (startS (do
      let r ← call (RG := SQ.Ans Unit) (postS z hz); if r.2.1 = 200 then spendS 100#u64 1#u64)))
    (fun s => s.charged = 1 ∧ s.honest.length = 1 ∧ ¬ (s.panicked ∨ s.Over k₀ ∨ s.Twice)) = 1 := by
  have f : foreign k₀ (.tables (Sk := Unit) (E := Unit)) [some (bytesV ref8)] [entry 100#u64] (fun _ => .inr fun _ _ => .Err .Fault)
      (planned (.from [entry 100#u64] (by simp; scalar_tac)) (.new _) 0#u8 (.from _ (body_len z hz)) 1#u64) = fun _ => (none, false) := by
    funext n
    refine (foreign_none _ _ n).resolve_right ?_
    rintro ⟨r, i, e, h⟩
    have wf : ∀ e ∈ entriesV [entry 100#u64], e.WF := by simpa [originV, site] using (site_wf (na := 100#u64) (by simp)).keys
    obtain ⟨x, q1, q2⟩ := val_of_spec (plan_spec (.from [entry 100#u64] (by simp; scalar_tac)) (.new _) 0#u8 (.from _ (body_len z hz)) 1#u64
      (short_of_ok (by simpa using wf)))
    have m := List.mem_reverse.1 (List.mem_of_getElem? e)
    rw [planned, q1] at m
    rcases x with p | _
    swap; · cases m
    have c := q2.parsed
    rw [if_neg (by simp)] at c
    obtain ⟨r', i', c1, c2, -⟩ := c
    have k := q2.keyed
    simp only [c1, c2, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq, Option.some.injEq] at m
    obtain ⟨rfl, rfl⟩ := m
    simp only [c1, c2, keysV, List.map_cons, List.map_nil, List.forall₂_cons, Option.map_some, Keyed] at k
    obtain ⟨⟨-, ⟨_, g, -⟩, -⟩, -⟩ := k
    exact h (by simpa [entriesV] using (List.getElem?_eq_some_iff.1 g).1)
  rw [← issued_accepted (M₀ := N₀) z hz, Tok.ledger, real_start, game_start]
  congr 3; funext m; congr 3
  simp only [wrap_bind, Model.wrap_call, postS, relay, Slice.from_val]
  erw [if_neg (not_not.2 (usable _ _ _)), f]
  simp only [bind_map_left, map_bind, post]
  congr 1; funext r
  split
  · rw [relay_spend]; simp
  · rfl

/-! ### The clauses of the winning conditions -/

def got (home : ℕ) (ext input : Bytes) : Redeemed := ⟨home, 0, ext, input, [], 100, 100⟩
def tagged : Kind := kinds[1]
def asked (ext : Bytes) : Book := ({ keys := 1 } : Book).answer (0, ext, [])

omit [Hashing 𝒪] in
/-- One token at two stores. -/
theorem twice_two_homes : Ledger.Twice { redeemed := [got 1 [] [7], got 0 [] [7]] } := by simp [Ledger.Twice, got]

omit [Hashing 𝒪] in
/-- Two tokens for one answered request, though two were charged; a token under other extensions than the request's, though
both were allowed; a token that was counted but not charged; and one whose extensions were never allowed. -/
theorem over_clauses :
    Ledger.Over { book := asked [], charged := 2, redeemed := [got 0 [] [8], got 0 [] [7]] } k₀ ∧
    Ledger.Over { book := asked [1], charged := 1, allowed := [[1], [2]], redeemed := [got 0 [2] [7]] } tagged ∧
    Ledger.Over { book := asked [], charged := 0, redeemed := [got 0 [] [7]] } k₀ ∧
    Ledger.Over { book := asked [1], charged := 1, allowed := [[2]], redeemed := [got 0 [1] [7]] } tagged ∧
    ¬ Ledger.Over { book := asked [1], charged := 1, allowed := [[1]], redeemed := [got 0 [1] [7]] } tagged := by
  have t : k₀.outputs = 1 ∧ tagged.outputs = 1 ∧ tagged.tagged = true := by decide
  refine ⟨.inl ⟨0, [], ?_⟩, .inl ⟨0, [2], ?_⟩, .inr (.inl ?_), .inr (.inr ?_), ?_⟩ <;>
    simp [Ledger.Over, Ledger.honest, got, asked, Book.answer, t, List.pwFilter, List.countP_cons]
  intro i x; split <;> simp_all

/-! ### The finder -/

omit [Hashing 𝒪] in
/-- One challenge, however often in force, gives no pair. -/
theorem collision_none (s : Tok.Ledger) (c) (h : ∀ x ∈ s.challenges, x = c) : s.collision = ([], []) := by
  rw [Ledger.collision, List.find?_eq_none.2]; · rfl
  rintro ⟨x, y⟩ m
  obtain ⟨a, b⟩ := List.pair_mem_product.1 m
  simp [h x a, h y b]

omit [Hashing 𝒪] in
/-- The collider loses if nothing is redeemed. -/
theorem collides_idle {Q R Leak} (S : Scheme Q R Leak) (M : Model Q R) (k home) :
    S.real (collides (M := M) S k home (pure ())) true = 0 := by
  have : collides (M := M) S k home (pure ()) = pure false := by
    show Comp.pure (decide _) = Comp.pure false
    exact congrArg Comp.pure (decide_eq_false fun h => h.1 rfl)
  rw [this, Scheme.real]
  show M.run (pure false) true = 0
  simp [run_pure']

end Sylvanite.Impl.Tok.Toy
