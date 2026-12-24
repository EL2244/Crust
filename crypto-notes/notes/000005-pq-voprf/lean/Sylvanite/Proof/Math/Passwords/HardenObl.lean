import Sylvanite.Proof.Math.Passwords.HardenOblStep
import Sylvanite.Proof.Math.Passwords.BridgeCostRun
import Sylvanite.Proof.Math.Passwords.LinHarden
import Sylvanite.Proof.Math.Passwords.ToolsRename
/-!
Lemmas for showing that a malicious service learns neither passwords, account names nor data keys: the hybrid with
handles from cells, its costs, and the loss.
-/
open ENNReal
namespace Sylvanite.Pw.Obl
open Final Final.Model Sylvanite.Comp Harden Back Privacy

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {blank : O} {ob : O → Bytes} {Leak : Type}
  (hard : Stretch → Bytes → Bytes → Bytes) {M : Model Bytes H} (S : Scheme Bytes H Leak)
  {X : Uc.Simulator M (ef.world ob blank) Leak} (ver : Bool) (shape : Bytes → Option Shape)
  (A : Adv M Leak Blind Blind.Ans Bool)

theorem pr_top (ω : Fn0 O) (b) {d : Bytes} (hd : d.length = 32) : PR (ef := ef) (blank := blank) ob ω
    (fun x y _ => x = y) [] (from' hard S X ver shape b d A) (sym hard S X ver shape (fun c => c) (handle (W := ef.world ob blank) b d) A) := by
  refine (PR.sim (fun (s : Back ℕ ℕ × HS X) (t : Sym × HS X) l => t.2 = eraseH X s.2 ∧ R ob hard ω b d l s.2 s.1 t.1)
    ?_ A ⟨rfl, rfl, rfl, rfl, rfl, .nil, by simp, .nil, rfl, .nil⟩).map fun _ _ _ _ e => e.1
  rintro (q | q | q) ⟨a, s⟩ ⟨c, _⟩ l ⟨rfl, h⟩
  · simp only [hybStep, symStep, eraseH, sim_erase, Functor.map_map]
    refine (PR.of_bis (sim_lists X (.inl q) s.2) l).map ?_
    rintro o _ l' e ⟨rfl, -, -, x, -⟩
    exact ⟨rfl, rfl, h.mono e (has_append (o := []) (by simpa using x))⟩
  · simp only [hybStep, symStep]
    cases e : c.need q with
    | none => exact step_run hd h q [] (by simp [e])
    | some n => exact .right (.inl _) (step_run hd h q _ fun _ e' => by cases e.symm.trans e'; rfl)
  · exact .pure ⟨rfl, rfl, h⟩

theorem hybrid_from (b) : hybrid hard S X ver (oblivious shape b) A =
    (bytes 32).bind fun d => (ef.model blank).run (from' hard S X ver shape b d A) :=
  Model.run_coin_bind (M := ef.model blank) (bytes 32) fun d => from' hard S X ver shape b d A

section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}
theorem sym_subst (up : ∀ {β}, (ef.world ob blank).M.Prog β → Comp Q R β) (hd) (g : ∀ q, Comp Q' R' (R q)) :
    (sym hard S X ver shape @up hd A).subst g =
      sym hard S X ver shape (fun c => (up c).subst g) (fun a => (hd a).subst g) A := by
  simp only [sym, subst_map, subst_sim]
  congr 2; funext q s
  rcases q with q | q | q
  · rfl
  · simp only [symStep, subst_bind]; cases s.1.need q <;> rfl
  · rfl
end

abbrev RE : Empty → Type := fun _ => Unit
/-- Handles from cells named by `ι`. -/
noncomputable def onCells {N : Type} (ι : Bytes × Bytes → N) :
    (ef.model blank).Adv (N ⊕ Empty) (SumR (fun _ => Block) RE) Bool :=
  sym hard S X ver shape (fun c => alone c)
    (fun a => first 32 <$> Model.call (RG := SumR (fun _ => Block) RE) (.inl (ι a))) A

theorem alone_subst {G G' β : Type} {RG : G → Type} {RG' : G' → Type} (c : (ef.model blank).Prog β)
    (g : ∀ q : ((ef.model blank).E ⊕ Pw.X) ⊕ G,
      (ef.model blank).Adv G' RG' (SumR (SumR (ef.model blank).RE (RX O)) RG q))
    (h : ∀ q, g (.inl q) = alone (Comp.ask q)) : (alone c).subst g = alone c := by
  simp only [alone, subst_subst] at h ⊢
  congr 1; funext q; erw [subst_ask, h, subst_ask]

theorem onCells_via {N N' : Type} (ι : Bytes × Bytes → N) (j : N → N')
    (g : ∀ q : N ⊕ Empty, (ef.model blank).Adv (N' ⊕ Empty) (SumR (fun _ => Block) RE) (SumR (fun _ => Block) RE q))
    (h : ∀ n, g (.inl n) = Model.call (RG := SumR (fun _ => Block) RE) (.inl (j n))) :
    via g (onCells hard S ver shape A (X := X) ι) = onCells hard S ver shape A (X := X) (j ∘ ι) := by
  rw [via, onCells, sym_subst, onCells]
  congr 1
  · funext β c; exact alone_subst c _ fun _ => rfl
  · funext a; erw [subst_map, subst_ask]; exact congrArg _ (h _)

def ins (r : Bytes) (k : Block) : Bytes := domain ++ frame "decoy handle" [first 32 k, r]

theorem avg_eq (b) : ((bytes 32).bind fun d => (ef.model blank).run (sym hard S X ver shape (fun c => c) (handle (W := ef.world ob blank) b d) A)) =
    runP _ ((onCells hard S ver shape A (X := X) fun a => ((), pick b a)).subst (keyed _ ins)) := by
  have : (PMF.uniformOfFintype (Unit → Block)).map (fun F => first 32 (F ())) = bytes 32 := by
    rw [← map_first (by decide), ← Sample.uniform_map_equiv (Equiv.funUnique Unit Block), PMF.map_comp]; rfl
  rw [eager (RP := fun _ : Unit => Block), ← this, PMF.bind_map]
  congr 1; funext F
  rw [Function.comp, ← runP_alone (RP := RE), alone, via, onCells, sym_subst, sym_subst]
  erw [sym_subst]
  congr 2
  funext β c
  rw [alone_subst c _ fun _ => rfl, alone_subst c _ fun _ => rfl]; rfl

theorem pairs_alone {β G : Type} {RJ : (Bytes × Bytes × Unit) ⊕ G → Type} (c : (ef.model blank).Prog β) (l) :
    (pairs (RJ := RJ) (alone c) l).All (·.2 = l) := by
  induction c with
  | pure a => exact .pure _ rfl
  | query q k ih => exact .query _ _ ih
  | sample p k ih => exact .sample _ _ fun r _ => ih r

theorem step_unknown (u q) (c : Sym) : (Sym.step shape u q c).All fun o => o.2.unknown = (c.need q).toList ++ c.unknown := by
  rcases q with _ | _ | ⟨_, _ | _, _⟩ | ⟨_, i⟩ | _ <;> simp only [Sym.step, Sym.need, Sym.begin]
  · exact .map (.of_forall _ fun _ => rfl)
  · split_ifs; exacts [.pure _ rfl, .map (.of_forall _ fun _ => rfl)]
  · split
    · split_ifs; exacts [.pure _ rfl, .map (.of_forall _ fun _ => rfl), .map (.of_forall _ fun _ => rfl)]
    · exact .pure _ rfl
  · split_ifs; exacts [.pure _ rfl, .map (.of_forall _ fun _ => rfl)]
  · cases c.opened[i]?; exacts [.pure _ rfl, .map (.of_forall _ fun _ => rfl)]
  · split; exacts [.pure _ rfl, .map (.of_forall _ fun _ => rfl), .map (.of_forall _ fun _ => rfl)]

theorem all_sim {Q Q' σ β : Type} {R : Q → Type} {R' : Q' → Type} {c : Comp Q R β} {Φ} (h : c.All Φ)
    (g : ∀ q, σ → Comp Q' R' (R q × σ)) (s) : (c.sim g s).All fun o => Φ o.1 := by
  induction h generalizing s with
  | pure a h => exact .pure _ h
  | query q k _ ih => exact (All.triv _).bind fun o _ => ih _ _
  | sample p k _ ih => exact .sample _ _ fun r e => ih r e _

theorem all_pairs {β G : Type} {RJ : (Bytes × Bytes × Unit) ⊕ G → Type} {c : (ef.model blank).Prog β} {Φ}
    (h : c.All Φ) (l) : (pairs (RJ := RJ) (alone c) l).All fun o => Φ o.1 ∧ o.2 = l :=
  (all_sim (h.subst _) _ l).and (pairs_alone c l)

theorem matched : (pairs (onCells hard S ver shape A (X := X) fun a => (a.1, a.2, ())) []).All fun o => Matched o.2 := by
  simp only [pairs, onCells, sym, sim_map, sim_sim, Functor.map_map]
  refine .map ((All.sim (fun s : (Sym × HS X) × List (Bytes × Bytes) => s.2 = s.1.1.unknown ∧ Matched s.2) ?_ A
    ⟨rfl, by simp [Matched]⟩).mono fun _ e => e.2)
  rintro (q | q | q) ⟨⟨c, s⟩, _⟩ ⟨e₀, m⟩ <;> dsimp only at e₀ m <;> subst e₀
  · exact .map ((all_pairs (Φ := fun o => o.2.1 = c) (.map (.of_forall _ fun _ => rfl)) _).mono
      fun _ e => by rw [e.2, e.1]; exact ⟨rfl, m⟩)
  · have k := fun u l => all_pairs (RJ := SumR (fun _ => Block) RE) (All.map
      (f := fun o : (q.Ans × Sym) × HS X => (o.1.1, o.1.2, o.2)) (T := fun o : q.Ans × Sym × HS X => o.2.1.unknown = (c.need q).toList ++ c.unknown)
      (all_sim (step_unknown shape u q c) (scall hard S X ver) s)) l
    simp only [symStep]
    cases e : c.need q with
    | none => exact .map ((k _ _).mono fun _ x => by rw [x.2, x.1, e]; exact ⟨rfl, m⟩)
    | some n =>
      refine .map (.query _ _ fun r => (k _ _).mono fun _ x => ?_)
      rw [x.2, x.1, e]
      refine ⟨rfl, ?_⟩
      have : ∀ u ∈ c.unknown, u.1 = n.1 ↔ u.2 = n.2 := by
        rcases q with _ | _ | ⟨_, _ | _, _⟩ | _ | _ <;> simp only [Sym.need, reduceCtorEq] at e
        split_ifs at e with h
        cases e
        simpa using h
      intro x hx y hy
      rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hy with rfl | hy
      · simp
      · exact ⟨fun e => ((this y hy).1 e.symm).symm, fun e => ((this y hy).2 e.symm).symm⟩
      · exact this x hx
      · exact m x hx y hy
  · exact .pure _ ⟨rfl, m⟩

theorem cells_eq : runP _ (onCells hard S ver shape A (X := X) fun a => ((), pick false a)) =
    runP _ (onCells hard S ver shape A (X := X) fun a => ((), pick true a)) := by
  have sw : ∀ ι : Bytes × Bytes → Bytes × Unit, runP _ (onCells hard S ver shape A (X := X) (Prod.swap ∘ ι)) =
      runP _ (onCells hard S ver shape A (X := X) ι) := fun ι => by
    rw [← reindex (ι := Sum.map Prod.swap id) (RP' := SumR (fun _ : Unit × Bytes => Block) RE)
      (Prod.swap_injective.sumMap Function.injective_id) (fun | .inl _ => id | .inr e => e.elim)
      (by rintro (_ | e); exacts [(PMF.map_id _).trans (unif_eq ..), e.elim]) (onCells hard S ver shape A ι),
      onCells_via hard S ver shape A ι Prod.swap _ fun _ => rfl]
  have := rename_arg (RZ := fun _ : Unit => Block) (RP := RE) (matched hard S ver shape A (X := X))
  have e₁ := onCells_via hard S ver shape A (X := X) (fun a => (a.1, a.2, ())) (fun q => (q.1, q.2.2))
    (byFst (RZ := fun _ : Unit => Block) (RP := RE)) fun _ => rfl
  have e₂ := onCells_via hard S ver shape A (X := X) (fun a => (a.1, a.2, ())) Prod.snd
    (bySnd (RZ := fun _ : Unit => Block) (RP := RE)) fun _ => rfl
  have := (congrArg _ e₁).symm.trans (this.trans (congrArg _ e₂))
  rw [show (fun a : Bytes × Bytes => ((), pick false a)) = Prod.swap ∘ fun a => (a.1, ()) from rfl,
    show (fun a : Bytes × Bytes => ((), pick true a)) = Prod.swap ∘ fun a => (a.2, ()) from rfl, sw, sw]
  convert this using 2 <;> rfl

/-! ### Costs -/
variable {a c qH q : ℕ}
  (hX : ∀ r s, (X.step r s).Cost (Sum.elim (Sum.elim (ef.world ob blank).M.cost fun _ => 1) fun _ => 1)
    (Sum.elim (fun r => a * Sum.elim M.cost (fun _ => 1) r) (fun _ => c) r))
  (hH : Hashes A qH) (hq : Calls A (Sum.elim (fun _ => 1) fun _ => 0) q)

def price (c : ℕ) : Price := { block := 1, gen := c, corrupt := c, eval := c + c, load := c, start := c, fin := c + 1 }
theorem covers : (price c).Covers 1 1 fun _ => c :=
  ⟨le_rfl, le_rfl, fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ => le_rfl⟩
include hX in
theorem simCosts : SimCosts X (Sum.elim (ef.world ob blank).M.cost fun _ => 1) 1 1
    (fun r => a * Sum.elim M.cost (fun _ => 1) r) fun _ => c :=
  ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ => Cost.ask _, hX⟩

include hH hq in
theorem adv_cost : A.Cost (Sum.elim (fun r => a * Sum.elim M.cost (fun _ => 1) r)
    (Sum.elim (Blind.cost (price c)) fun _ => 0)) (a * qH + (2 * c + 6) * q) :=
  ((Cost.smul a hH).add (Cost.smul (2 * c + 6) hq)).mono_weight (by
    rintro (r | r | r) <;> simp
    cases r <;> simp [Blind.cost, price] <;> omega)

include hX hH hq in
theorem from_cost (b d) : SCost (Sum.elim (ef.model blank).cost fun _ => 1) (from' hard S X ver shape b d A)
    (a * qH + (2 * c + 6) * q) := by
  refine (SP.sim (fun s : Back ℕ ℕ × HS X => s.1.shop.Small ∧ Single s.2.2.2) (fit := fun _ _ => True) ?_
    (.of_cost (adv_cost A hH hq)) ⟨⟨by simp, by simp⟩, by simp [Single]⟩).map (fun _ _ => trivial) le_rfl
  rintro (r | r | r) s h
  · exact ((simCosts hX).sim _ _).map (fun _ e => ⟨trivial, h.1, by simpa [Single, e] using h.2⟩) le_rfl
  · exact (party_cost hard S ver (simCosts hX) covers (Back.step_cost shape b r h.1) h.2).map
      (fun _ e => ⟨trivial, e⟩) le_rfl
  · exact SP.pure' ⟨trivial, h⟩

include hX in
theorem scall_cost (r : Call ℕ ℕ ℕ) (s : HS X) (h : Single s.2.2) : SP (Sum.elim (ef.world ob blank).M.cost fun _ => 1)
    (fun _ _ => True) (fun o => r.fit o.1 ∧ Single o.2.2.2) (scall hard S X ver r s) ((price c).of r) := by
  have k := fun r => hcall_cost hard S ver (simCosts hX) covers r s h
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | ⟨j, r⟩
  case finalize =>
    simp only [scall, finS]
    split
    · exact ⟨trivial, h⟩
    · rename_i x e
      have e := h _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
      refine SP.map (P := fun o => Single o.2.2.2) (((simCosts hX).sim _ _).map (fun o e' => ?_) le_rfl)
        (fun _ e => ⟨trivial, e⟩) (Nat.le_succ c)
      have : ∀ y, some y ∈ o.2.2.sessions.set j (some { x with isOpen := false }) → y.inputs.length = 1 := fun y m =>
        (List.mem_or_eq_of_mem_set m).elim (fun m => h y (e' ▸ m)) fun m => by cases m; exact e
      split
      · exact this
      · rename_i z
        split_ifs at z
        exact fun y m => this y (by rw [(settle_some ver z).2] at m; exact m)
  all_goals exact k _

def Sym.Small (s : Sym) : Prop := ∀ j, some j ∈ s.jobs → j.p.states.length ≤ 2

theorem Sym.step_cost (p : Price) (u r) {s : Sym} (h : s.Small) : Sp p (·.2.Small) (Sym.step shape u r s) (r.cost p) := by
  have bg : ∀ {s : Sym} (_ : s.Small) {cf first n} (_ : ∀ w, SpP p (·.2.p.states.length ≤ 2) (first w) n),
      Sp p (·.2.Small) (s.begin cf first) n := fun h _ _ _ hf =>
    ((web_cost _ _).zb fun w _ => hf w).run.map fun r e j m => by
      rcases List.mem_append.1 m with m | m
      · exact h j m
      · cases r <;> simp [Except.toOption] at m
        exact m ▸ e
  have go : ∀ k w r n v kd, n ≤ k → k ≤ 2 → SpP p (·.2.p.states.length ≤ 2) (Sym.go shape w r n v kd) (p.start * k) :=
    fun k _ _ _ _ _ e e' => (start_cost shape k _ _ _ _ e).map (fun _ x => x.trans e') le_rfl
  rcases r with _ | _ | ⟨_, _ | _, _⟩ | ⟨_, i⟩ | ⟨j, _⟩ <;> simp only [Sym.step, Blind.cost]
  · exact (SP.ask _).map (fun _ _ => h) le_rfl
  · exact .ite (fun _ => h) fun _ => bg h fun _ => (SpP.check ..).zb fun _ _ => (SpP.rand _).bind fun _ _ =>
      (SpP.enrolment ..).zb fun _ e => (go 2 _ _ _ _ _ e le_rfl).mono fun _ => id
  · split
    · exact .ite (fun _ => h) fun _ => bg h fun _ => (go 1 _ _ _ _ _ le_rfl one_le_two).mono fun _ => id
    · exact h
  · exact .ite (fun _ => h) fun _ => bg (s := { s with unknown := _ :: s.unknown }) h fun _ =>
      (go 1 _ _ _ _ _ le_rfl one_le_two).mono fun _ => id
  · cases s.opened[i]?
    · exact h
    · exact bg h fun _ => (SpP.enrolment ..).zb fun _ e => (SpP.check ..).zb fun _ _ => go 2 _ _ _ _ _ e le_rfl
  · have k : ∀ x, some x ∈ s.jobs.set j none → x.p.states.length ≤ 2 := fun x m =>
      h x ((List.mem_or_eq_of_mem_set m).resolve_right (by simp))
    split
    · exact h
    all_goals
      rename_i e
      have := h _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
    · exact (((SpP.agree 2 this).bind (T := fun _ => True) (fun _ _ => (SpP.lift _).discard'.zb fun _ _ => .pure' trivial)
        le_rfl).run.map (fun _ _ => k))
    · exact (((SpP.agree 2 this).bind (T := fun _ => True) (fun _ _ => (SpP.check ..).mono fun _ _ => trivial)
        le_rfl).run.map (fun _ _ => k))

theorem sp_alone {β G : Type} {RG : G → Type} {w u P} {p : (ef.model blank).Prog β} {n}
    (h : SP w (fun _ _ => True) P p n) : SP (Sum.elim w u) (fun _ _ => True) P (alone (RG := RG) p) n :=
  SP.subst (fun q => SP.ask (R := SumR (SumR (ef.model blank).RE (RX O)) RG) (.inl q)) h

include hX hH hq in
theorem cells_hashes {N} (ι : Bytes × Bytes → N) :
    Hashes (onCells hard S ver shape A (X := X) ι).prune (a * qH + (2 * c + 6) * q) := by
  refine SP.prune (P := fun _ => True) ((SP.sim (fun s : Sym × HS X => s.1.Small ∧ Single s.2.2.2) (fit := fun _ _ => True) ?_
    (.of_cost (adv_cost A hH hq)) ⟨by simp [Sym.Small], by simp [Single]⟩).map (fun _ _ => trivial) le_rfl)
  rintro (r | r | r) s h
  · exact sp_alone (((simCosts hX).sim _ _).map (fun _ e => ⟨trivial, h.1, by simpa [Single, e] using h.2⟩) le_rfl)
  · refine SP.bind (P := fun _ => True) (m := 0) ?_ fun u _ => sp_alone ((SP.sim (fun s : HS X => Single s.2.2)
      (scall_cost hard S ver hX) (Sym.step_cost shape _ u r h.1) h.2).map (fun _ e => ⟨trivial, e⟩) le_rfl)
    cases s.1.need r; exacts [trivial, (SP.ask _).map (fun _ _ => trivial) le_rfl]
  · exact SP.pure' ⟨trivial, h⟩

/-- The loss on each side, for `T` oracle queries and `q` calls. -/
noncomputable def loss (L : Loss) (lossP : ℕ → ℝ≥0∞) (T q : ℕ) : ℝ≥0∞ :=
  L.coll T + lossP T + L.search T (1 / 2 ^ num(digestBits)) + L.keys T q (1 / 2 ^ 256)

end Sylvanite.Pw.Obl
