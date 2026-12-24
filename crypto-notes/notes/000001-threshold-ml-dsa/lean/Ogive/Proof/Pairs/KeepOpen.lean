import Ogive.Proof.Pairs.KeepOpenB
/-! # Open keeps what holds between moves -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop Keeper
open Ogive.Front (Shadow Inner)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ : Trace slots Γ} {σ : State slots Γ}
  {t : Shadow (.pairs slots) Γ} {i : Γ.Party} {pid : Hash} {b K : ℕ} {cm : Fin 4 → Hash} {sum : Fin 64 → Γ.ρ.Wrap}
theorem asked_content {k : Keeper slots Γ} {P} (pool : k.pools pid = some P) (o : Opens g i k pid P b K cm sum) :
    onH (.content pid P.S b K cm sum) ∈ asked g (Ogive.open i k pid b K cm sum) := by
  have e : Ogive.open i k pid b K cm sum = orElse (k.setBlock (pid, b) none) (do
      let sd ← up (sdOf i pid b K)
      test (k.blocks (pid, b) = some (.committed K) ∧ sum = below K sum ∧ cm P.p = (← up (H (.commit pid b K i sd))).1)
      let ct ← up (H (.content pid P.S b K cm sum))
      let theirs ← up <| each 4 fun l => if (Form.pairs slots).Partners P.p l then F (.gate (P.S l) i ct) else pure 0
      let own ← up <| each 4 fun l => if (Form.pairs slots).Partners P.p l then F (.gate i (P.S l) ct) else pure 0
      pure ((sd + ∑ l, theirs l, own), k.setBlock (pid, b) (some (.opened K cm sum ct)))) := by
    rw [Ogive.open, pool, need_some]
  have lift {α β : Type} (p : Pairs.Code slots Γ α) (f : α → Pairs.Step slots Γ β) : asked g (up p >>= f).run = asked g (f (eval g p)).run ++ asked g p := by
    refine (asked_bind g (up p).run _).trans ?_
    rw [eval_up]; exact congrArg (_ ++ ·) ((asked_bind g p _).trans (List.nil_append _))
  rw [e, orElse, asked_map, lift, lift, test, if_pos (by exact o), need_some, lift]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (.head _)))
theorem openA_tri (c : Clean ℓ g v) (inv : Inv a s rest g v ℓ σ t) (table : Tabled g ℓ t) (n : ¬ InB i) :
    Tri (answers a.2 s g v) (Lawful · g) (Clean · g v) (run (Ogive.open i (σ.keepers i) pid b K cm sum) t) ℓ
      (OpenStep a s rest g v ℓ σ t i pid b K cm sum) := by
  refine safe_run (noDraw_open _ _ _ _ _ _ _) c ((askable_open n b K cm sum).asked g) fun c' => ⟨c', table.opened _, rfl, ?_⟩
  by_cases o : ∃ P, (σ.keepers i).pools pid = some P ∧ Opens g i (σ.keepers i) pid P b K cm sum
  · obtain ⟨P, pool, o⟩ := o
    have sub := List.subset_append_right ((asked g (Ogive.open i (σ.keepers i) pid b K cm sum)).map Op.pub) ℓ
    refine .inr ⟨by rw [eval_open g i _ pid pool o]; rfl, _, P, pool, by rw [eval_open g i _ pid pool o], fun y string => ?_⟩
    exact frame_open pool o.1 string sub ⟨(inv.pools.pool i pid P pool).1.mono sub, List.mem_append_left _ (List.mem_map_of_mem (asked_content pool o)), rfl⟩
      (fun m => (n m).elim) new_pub rfl (List.Subset.refl _) (fun _ _ => .inl) (List.Subset.refl _) (.inl rfl)
  · have e := eval_open_none g i (σ.keepers i) pid (a := b) (K := K) (cm := cm) (sum := sum) fun P pool m => o ⟨P, pool, m⟩
    refine .inl ⟨by rw [e], ?_⟩
    rw [e]; exact frame_clear
theorem read_after (k : Keeper slots Γ) (X : Finset (Hash × ℕ)) : ({ σ with keepers := update σ.keepers i k, attempts := X } : State slots Γ).read s v =
    { σ.read s v with keepers := update (σ.read s v).keepers i (k.map (After.read v)), attempts := X } := by
  simp only [State.read]; congr 1; funext j
  simp only [update_apply]; split_ifs <;> rfl
/-- The state after the step returned r. -/
def afterStep {β : Type} (σ : State slots Γ) (i : Γ.Party) (pid : Hash) (b K : ℕ) (r : Option β × Keeper slots Γ) : State slots Γ :=
  { σ with keepers := update σ.keepers i r.2, attempts := if r.1.isSome then σ.attempts ∪ block pid b K else σ.attempts }
theorem linked_tri (hv : Solves g v) (c : Clean ℓ g v) (good : Good a s g v (σ.read s v) (σ, t) ℓ) (cap : (σ.attempts ∪ block pid b K).card ≤ Γ.Qa) (link) :
    Tri (answers a.2 s g v) (Lawful · g) (Clean · g v) (linked pid (σ.keepers i) b link
      (if InB i then openB a.2 i pid (σ.keepers i) b K cm sum else run (Ogive.open i (σ.keepers i) pid b K cm sum)) t) ℓ fun r ℓ' =>
      r.1 = eval g (linked pid (σ.keepers i) b link (Ogive.open i (σ.keepers i) pid b K cm sum)) ∧
        Good a s g v ((afterStep σ i pid b K r.1).read s v) (afterStep σ i pid b K r.1, r.2) ℓ' := by
  unfold linked
  rcases e : ((σ.keepers i).pools pid).filter _ with _ | P
  · refine ⟨rfl, ?_⟩
    simp only [afterStep, Option.isSome_none, Bool.false_eq_true, if_false]
    rcases key : σ.key with _ | rest
    · have k : (σ.keepers i).setBlock (pid, b) none = σ.keepers i := by
        rw [(good.idle key).2.2.1 i]; simp only [setBlock, Keeper.empty, update_eq_self_iff.2 rfl]
      rw [k, update_eq_self, ← key]; exact good
    · rw [← key]; exact good.frame key c.sound c (by simpa using frame_clear (l := [])) rfl good.table rfl rfl
  obtain ⟨pool, same⟩ := Option.filter_eq_some_iff.1 e
  rcases key : σ.key with _ | rest
  · rw [(good.idle key).2.2.1 i] at pool; cases pool
  have inv := good.inv rest key
  refine tri_codeMap.2 (Tri.mono (P := OpenStep a s rest g v ℓ σ t i pid b K cm sum) (tri_ite.2 ⟨fun m => openB_tri hv c inv good.table m cap,
    fun n => openA_tri c inv good.table n⟩) fun r ℓ' ⟨c', tab, val, f⟩ => ?_)
  simp only [Option.elim_some, eval_map, ← val, true_and, afterStep]
  rcases f with ⟨n, f⟩ | ⟨y, ct, P', pool', k, f⟩
  · simp only [n, Option.isSome_none, Bool.false_eq_true, if_false]
    exact good.frame key c.sound c' f rfl tab rfl rfl
  · obtain rfl := Option.some.inj (pool.symm.trans pool')
    simp only [y, if_true, k]
    exact good.frame key c.sound c' (f _ fun z u => by simpa [u, eq_comm] using same) rfl tab rfl rfl
theorem keepsOpen : KeepsOpen := by
  rintro slots Γ a s g v hv (_ | m) σ₀ ⟨σ, t⟩ ℓ hP good c
  · exact hP.elim
  rcases m with _ | _ | _ | _ | ⟨i, pid, b, K, cm, sum, link⟩ | _ | _ | _ | _ <;> try exact hP.elim
  obtain rfl := good.read
  refine safe_iff.2 (tri_map.2 (tri_ite.2 ⟨fun cap => ?_, fun cap => ?_⟩))
  swap
  · have e : eval g (reply₀ a (some s) (.inr (.open i pid b K cm sum link)) (σ.read s v)) = (none, σ.read s v) := by
      simp only [reply₀, Pairs.answer]; rw [if_neg (by exact cap)]; rfl
    rw [e]; exact ⟨rfl, good⟩
  have real : eval g (reply₀ a (some s) (.inr (.open i pid b K cm sum link)) (σ.read s v)) =
      let r := eval g (linked pid (σ.keepers i) b link (Ogive.open i (σ.keepers i) pid b K cm sum))
      (r.1, (afterStep σ i pid b K r).read s v) := by
    simp only [reply₀, Pairs.answer]; rw [if_pos (by exact cap)]
    simp only [Pairs.State.at, eval_map, afterStep, read_after]
    rw [show (σ.read s v).keepers i = (σ.keepers i).map (After.read v) from rfl, openA_real, eval_map]
    split_ifs <;> rfl
  rw [real]
  refine tri_codeMap.2 (tri_codeMap.2 ((linked_tri (cm := cm) (sum := sum) hv c good cap link).mono fun r ℓ' ⟨e, h⟩ => ?_))
  dsimp only
  rw [← e]
  refine ⟨rfl, ?_⟩
  rcases r with ⟨⟨_ | y, k⟩, t'⟩ <;> exact h
end Ogive.Pairs.Sym
