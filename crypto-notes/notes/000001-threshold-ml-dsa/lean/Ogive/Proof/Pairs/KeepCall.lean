import Ogive.Proof.Pairs.KeepCallBase
/-! # Call at a party of B -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop Keeper
open Ogive.Front (Shadow)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ : Trace slots Γ}
  {σ : State slots Γ} {t : Shadow (.pairs slots) Γ} {σ₀ : Pairs.State slots Γ}
theorem read_kept {y : After slots Γ} {c} (e : y.chain = some c) (n : ℕ) : (y.read v).chain.bind (·.kept n) =
    (c.kept n <|> y.gone n).map fun z => { z with shown := (y.sym n).elim z.shown fun e => v (.sho y.pid y.S c.d e n) } := by
  simp only [After.read, e, Option.map_some, Option.bind_some]
theorem callB_ends (sol : Solves g v) (G : Good a s g v σ₀ (σ, t) ℓ) (cl : Clean ℓ g v) (key : σ.key = some rest) {i} (b : InB i) (d₁ n value) :
    Steady a s g v (callB (σ.keepers i) d₁ n value t) ℓ (Ends a s g v σ₀ σ i (eval g (Pairs.call a.2 (piecesOf Γ s rest) (σ₀.keepers i) d₁ n value))) := by
  have I := G.inv rest key
  have h₀ : Track a s rest g v ℓ σ t ℓ t := .start cl G.table
  have k₀ : σ₀.keepers i = (σ.keepers i).map (After.read v) := by rw [G.read]; rfl
  have lists {l l₀} (e : (σ.keepers i).lists d₁ = some l) (e₀ : (σ₀.keepers i).lists d₁ = some l₀) : l₀ = l.map (After.read v) := by
    rw [k₀, map_lists, e] at e₀; exact (Option.some.inj e₀).symm
  refine tri_orElse.2 (tri_need.2 ⟨fun e => h₀.shut G cl key (eval_call_none fun l _ _ e₀ => ?_), fun l e => ?_⟩)
  · rw [k₀, map_lists, e] at e₀; cases e₀
  refine tri_need.2 ⟨fun e' => h₀.shut G cl key (eval_call_none fun l₀ _ _ e₀ e₁ => ?_), fun P e' => ?_⟩
  · cases lists e e₀; rw [k₀, map_pools, e'] at e₁; cases e₁
  refine tri_need.2 ⟨fun ec => h₀.shut G cl key (eval_call_none fun l₀ _ _ e₀ _ e₂ => ?_), fun c ec => ?_⟩
  · cases lists e e₀; simp only [After.read, ec, Option.map_none, Option.bind_none] at e₂; cases e₂
  refine tri_need.2 ⟨fun ey => h₀.shut G cl key (eval_call_none fun l₀ _ _ e₀ _ e₂ => ?_), fun y ey => ?_⟩
  · cases lists e e₀; rw [read_kept ec, ey] at e₂; cases e₂
  have kept {l₀ y₀} (e₀ : (σ₀.keepers i).lists d₁ = some l₀) (e₂ : l₀.more.chain.bind (·.kept n) = some y₀) :
      y₀ = { y with shown := (l.more.sym n).elim y.shown fun e => v (.sho l.more.pid l.more.S c.d e n) } := by
    cases lists e e₀; rw [read_kept ec, ey] at e₂; exact (Option.some.inj e₂).symm
  refine tri_test.2 ⟨fun z => h₀.shut G cl key (eval_call_none fun l₀ _ _ e₀ _ e₂ w => ?_), fun z => ?_⟩
  · cases kept e₀ e₂; exact z ⟨w.1, w.2.2⟩
  obtain ⟨r, m, L, h₁, -, -, h₂, h₃, -⟩ := I.lists.held i d₁ l e
  obtain ⟨p, c₁, -⟩ := I.pools.pool i _ P e'
  have eS : P.S = r.S := p.unique cl (h₁ ▸ L.pool)
  obtain ⟨lv, live, C⟩ := (I.chains.chain i d₁ l c r e ec m).2.2.2 b
  refine tri_optionBind.2 ?_
  rcases es : l.more.sym n with _ | u
  · have ek : c.kept n = some y := by
      rcases ek : c.kept n with _ | y'
      · rw [ek] at ey; obtain ⟨-, u, eu, -⟩ := C.gone n y ey; rw [es] at eu; cases eu
      · rw [ek] at ey; exact ey
    obtain ⟨-, len, pick, flag, J⟩ := C.kept n y ek
    have J := (J z.2).1 es
    by_cases w : value = y.shown
    swap
    · refine tri_needRun.2 ?_
      rw [if_neg w]
      refine h₀.shut G cl key (eval_call_none fun l₀ _ _ e₀ _ e₂ w' => ?_)
      cases kept e₀ e₂; rw [es] at w'; exact w w'.2.1
    refine tri_needRun.2 ?_
    rw [if_pos w]
    obtain ⟨-, r', l', L', -, lives, placed⟩ := I.lists.live d₁ lv live
    obtain ⟨rfl, rfl⟩ := L'.unique cl L
    have at' := pickAt_place pick
    have T := L.taken _ (List.mem_of_getElem? at')
    have q : Pooled g ℓ y.x.pid P.S := eS ▸ T.pooled
    have pl := placed n len _ at'
    rw [pick, ← flag, z.2] at pl
    refine tri_liftBind.2 (tri_codeBind.2 (h₀.op (.seat ..) q (h₀.seat I q) fun h₄ => tri_codeBind.2 (h₄.op (.frees ..) trivial ⟨⟨_, _, .tail _ pl⟩, trivial⟩ fun h₅ =>
      h₅.op (.look _) trivial ⟨trivial, fun x j => ?_, trivial⟩ fun h₆ => tri_optionPure.2 ⟨?_, ?_⟩)))
    · cases List.mem_singleton.1 j; exact .tail _ (.head _)
    · rw [eval_call_some (l := l.map (After.read v)) (P := P) (y := y) (by rw [k₀, map_lists, e]; rfl) (by rw [k₀]; exact e')
        (by rw [read_kept ec, ey, es]; rfl) ⟨z.1, w, z.2⟩, (seated_inB p.1).1 (c₁ ▸ b), sol.tested a.2 s P.S (piecesOf Γ s rest) (update_self ..) (x := y.x) T.1, k₀]
      simp only [Option.elim_some, map_release, map_shut]; rfl
    · refine h₆.good G cl key ⟨by simp only [Option.elim_some, setList, release], by simp only [Option.elim_some, setList, release]⟩
        (.one (m := .close d₁ l (n + 1)) e ⟨Nat.le_add_left _ _, fun _ => ⟨lv, live, not_lt.1 fun x => lives.early n x J⟩⟩) rfl
  · have pr : Proper ℓ g (.sho l.pid P.S c.d u n) := by
      rw [h₁, eS]
      rcases ek : c.kept n with _ | y'
      · rw [ek] at ey; obtain ⟨-, u', eu, pr⟩ := C.gone n y ey; rw [es] at eu; cases eu; exact pr
      · rw [ek] at ey; cases ey; exact ((C.kept n y ek).2.2.2.2 z.2).2 u es
    refine tri_liftBind.2 (tri_codeBind.2 (h₀.op (.test _) trivial ⟨trivial, fun x j => ?_, trivial⟩ fun h₄ => ?_))
    · cases List.mem_singleton.1 j; exact pr
    have no := h₄.clean.tests _ (.head _)
    refine h₄.op (.check _) trivial ⟨decide_eq_false no, trivial⟩ fun h₅ => tri_fail.2 (h₅.shut G cl key (eval_call_none fun l₀ _ _ e₀ _ e₂ w' => no ?_))
    cases kept e₀ e₂
    have := w'.2.1
    rw [es, h₂, h₃, ← h₁, ← eS] at this; exact this
theorem keepsCall : KeepsCall := by
  rintro slots Γ a s g v sol (z | m) σ₀ ⟨σ, t⟩ ℓ b G cl
  · exact b.elim
  cases m with
  | call i d₁ n value => exact stays_keyed G (fun rest => if_pos b) fun rest key => callB_ends sol G cl key b d₁ n value
  | _ => exact b.elim
end Ogive.Pairs.Sym
