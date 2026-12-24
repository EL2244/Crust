import SeedEngine.Proof.Game.MidUnfold
/-! Programs that call the hash only: views that a party takes, and trees. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {j : G.H}

/-- Programs that call the hash only leave the helper's state as it is. -/
theorem inner_hash (mode : Bool) {β : Type} (p : Prog G.Hash (Hash.Ans G) β) (V : Vault G) (Tp : Tape G) :
    lawWith (inner X M mode) (p.via fun c => adv (.hash c)) (V, Tp) =
      (lawWith (tape X) (lift p) Tp).map fun r => (r.1, V, r.2) := by
  induction p using Prog.induction_do generalizing Tp with
  | hp a => rw [via_pure, lift_pure, lawWith_pure, lawWith_pure, PMF.pure_map]
  | hs β l f ih =>
    rw [via_bind, via_sample, lift_bind, lift_sample, lawWith_sample_seq, lawWith_sample_seq, PMF.map_bind]
    simp only [ih]
  | hc x f ih =>
    rw [via_bind, via_call, lift_bind, lift_call, lawWith_seq, run_hash, lawWith_call_seq, PMF.map_bind, PMF.bind_map]
    simp only [Function.comp_def, ih]

section Via
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

theorem grow_via (ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)) (k : (x : Q) → Prog Q' R' (R x)) (g : G.Dg)
    (part : ℕ → (ℕ → G.K.Λ) → Prog Q R (G.K.Λ × G.K.Λ)) (n : ℕ) :
    (grow ask g j part n).via k = grow (fun z => (ask z).via k) g j (fun i z => (part i z).via k) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [grow, via_bind, via_pure, ih]

theorem trees_via (ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)) (k : (x : Q) → Prog Q' R' (R x)) (P : G.Program) (g : G.Dg)
    (m : G.Msg) (l : List G.H) : (trees ask P g m l).via k = trees (fun z => (ask z).via k) P g m l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [trees, via_bind, via_pure, ih, grow_via]

theorem advance_via (ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)) (P : G.Program) (v : G.View)
    (sent : G.Msg) (e : G.Str) : advance ask X P j v sent e = (advance call X P j v sent e).via ask := by
  unfold advance
  dsimp only
  split
  · rfl
  · simp only [via_ite, via_bind, via_pure, via_call, via_map, trees_via]

/-- A tree whose parts are computed is a program over the hash. -/
theorem grow_pure (ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)) (g : G.Dg) (part : ℕ → (ℕ → G.K.Λ) → G.K.Λ × G.K.Λ) (n : ℕ) :
    grow ask g j (fun i z => pure (part i z)) n = (grow call g j (fun i z => pure (part i z)) n).via ask := by
  rw [grow_via]; simp only [via_call, via_pure]
end Via

variable {Tp Tp' : Tape G}

theorem mem_lift_bind {α β : Type} {p : Prog G.Hash (Hash.Ans G) α} {f : α → Prog G.Hash (Hash.Ans G) β} {r : β × Tape G} :
    r ∈ (lawWith (tape X) (lift (p >>= f)) Tp).support ↔
      ∃ x ∈ (lawWith (tape X) (lift p) Tp).support, r ∈ (lawWith (tape X) (lift (f x.1)) x.2).support := by
  rw [lift_bind, mem_lawWith_seq]

theorem mem_lift_pure {α : Type} {a : α} {r : α × Tape G} : r ∈ (lawWith (tape X) (lift (pure a)) Tp).support ↔ r = (a, Tp) := by
  rw [lift_pure, mem_lawWith_pure]

theorem mem_lift_call {z : G.Hash} {r} (hr : r ∈ (lawWith (tape X) (lift (call z)) Tp).support) : r.2.tab z = some r.1 := by
  rw [lift_call, lawWith_call] at hr
  rw [(mem_tape_hash hr).1]; simp only [update_self]

theorem lift_grows {α : Type} {p : Prog G.Hash (Hash.Ans G) α} {r} (hr : r ∈ (lawWith (tape X) (lift p) Tp).support) :
    Grows Tp.tab r.2.tab := (run_later _ _ r hr).tab

/-- Calls of the hash keep salts, the mark, the early names and the lasting values. -/
theorem lift_keeps {α : Type} (p : Prog G.Hash (Hash.Ans G) α) : ∀ r ∈ (lawWith (tape X) (lift p) Tp).support,
    r.2.salts = Tp.salts ∧ r.2.marked = Tp.marked ∧ r.2.early = Tp.early ∧ r.2.drawn = Tp.drawn ∧ r.2.las = Tp.las := by
  rw [lift, lawWith_via]
  refine lawWith_inv (Inv := fun s : Tape G => s.salts = Tp.salts ∧ s.marked = Tp.marked ∧ s.early = Tp.early ∧
    s.drawn = Tp.drawn ∧ s.las = Tp.las) (fun z s hs r hr => ?_) p ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [lawWith_call] at hr
  rw [(mem_tape_hash hr).1]
  simpa using hs

theorem Grown.congr {T : Tb G} {g part part' n d z} (w : Grown T g j part n d z) (e : ∀ i < n, part i = part' i) :
    Grown T g j part' n d z := by
  induction w with
  | zero => exact .zero
  | succ _ k ih => exact .succ (ih fun i hi => e i (Nat.lt_succ_of_lt hi)) (e _ (Nat.lt_succ_self _) ▸ k)

/-- What a tree with computed parts gives: the calls stand, and part `i` is computed on coins that agree below `i`. -/
theorem mem_grow_pure {g : G.Dg} {part : ℕ → (ℕ → G.K.Λ) → G.K.Λ × G.K.Λ} {n : ℕ} {r}
    (hr : r ∈ (lawWith (tape X) (lift (grow call g j (fun i z => pure (part i z)) n)) Tp).support) :
    Grown r.2.tab g j r.1.2.2 n r.1.1 r.1.2.1 ∧ (∀ i < n, ∃ z, (∀ k < i, z k = r.1.2.1 k) ∧ r.1.2.2 i = part i z) ∧
      ∀ i, n ≤ i → r.1.2.2 i = 0 := by
  induction n generalizing r with
  | zero => obtain rfl := mem_lift_pure.1 hr; exact ⟨.zero, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ n ih =>
    rw [grow, mem_lift_bind] at hr
    obtain ⟨y, hy, hr⟩ := hr
    rw [pure_bind, mem_lift_bind] at hr
    obtain ⟨a, ha, hr⟩ := hr
    obtain rfl := mem_lift_pure.1 hr
    obtain ⟨w, p, z⟩ := ih hy
    refine ⟨.succ ((w.mono (lift_grows ha)).congr fun i hi => (update_of_ne hi.ne _ _).symm) ?_, fun i hi => ?_, fun i hi => ?_⟩
    · show a.2.tab (.link g j (n + 1) y.1.1 (update y.1.2.2 n (part n y.1.2.1) n)) = _
      rw [update_self]; exact mem_lift_call ha
    · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | lt
      · exact ⟨y.1.2.1, fun k hk => (update_of_ne hk.ne _ _).symm, update_self ..⟩
      · obtain ⟨z', e, e'⟩ := p i lt
        exact ⟨z', fun k hk => (e k hk).trans (update_of_ne (hk.trans lt).ne _ _).symm, (update_of_ne lt.ne _ _).trans e'⟩
    · exact (update_of_ne (by omega) _ _).trans (z i (by omega))

theorem mem_trees {P : G.Program} {g : G.Dg} {m : G.Msg} {l : List G.H} {r}
    (hr : r ∈ (lawWith (tape X) (lift (trees call P g m l)) Tp).support) (j : G.H) :
    if j ∈ l then ∃ h, Grown r.2.tab g j (m.part j) (parts (P.layers j)) h (r.1 j) else r.1 j = 0 := by
  induction l generalizing r Tp with
  | nil => obtain rfl := mem_lift_pure.1 hr; simp
  | cons a l ih =>
    rw [trees, mem_lift_bind] at hr
    obtain ⟨y, hy, hr⟩ := hr
    rw [mem_lift_bind] at hr
    obtain ⟨z, hz, hr⟩ := hr
    obtain rfl := mem_lift_pure.1 hr
    by_cases e : j = a
    · subst e
      obtain ⟨w, p, -⟩ := mem_grow_pure (part := fun i _ => m.part j i) hy
      rw [if_pos List.mem_cons_self]
      exact ⟨_, by simpa only [update_self] using (w.mono (lift_grows hz)).congr fun i hi => (p i hi).choose_spec.2⟩
    · simpa only [List.mem_cons, e, false_or, update_of_ne e] using ih hz

theorem step_snoc (v : G.View) (a : G.Step × G.Dg) :
    (View.seen ⟨v.rid, v.steps ++ [a]⟩).step (v.len + 1) = a.1 := by simp [Seen.step, View.seen, View.len]

theorem step_snoc_le (v : G.View) (a : G.Step × G.Dg) {r : ℕ} (hr : r ≤ v.len) :
    (View.seen ⟨v.rid, v.steps ++ [a]⟩).step r = v.seen.step r := by
  unfold Seen.step View.seen
  split
  · rfl
  · rw [List.map_append, List.getElem?_append_left (by simp only [List.length_map, View.len] at *; omega)]

/-- What a view that a party takes is. -/
theorem mem_advance {P : G.Program} {v v' : G.View} {sent : G.Msg} {e : G.Str} {Tp Tp' : Tape G} (hl : Leads X Tp.tab P v.rid v)
    (lt : v.len < P.last) (hr : (some v', Tp') ∈ (lawWith (tape X) (lift (advance call X P j v sent e)) Tp).support) :
    Leads X Tp'.tab P v.rid v' ∧ v'.rid = v.rid ∧ v'.len = v.len + 1 ∧ v'.upto v.len = v ∧
    (∀ y, P.when y = v'.len → P.owner y = some j → P.reply v'.seen y = sent y) ∧
    (v'.len ≤ P.depth → P.test v'.len (P.pub (P.replies v'.seen))) ∧
    (j ∈ P.preparers → Clear P v.seen → Clear P v'.seen) := by
  unfold advance at hr
  dsimp only at hr
  split at hr
  · cases mem_lift_pure.1 hr
  rename_i m rd
  split at hr
  · cases mem_lift_pure.1 hr
  rename_i own
  rw [mem_lift_bind] at hr
  obtain ⟨a, ha, hr⟩ := hr
  have key : ∃ (o : G.Expansion) (z : G.H → ℕ → G.K.Λ), Grows a.2.tab Tp'.tab ∧
      (if P.Linked ∧ v.len + 1 = P.tied + 1 then ∃ b, Tp'.tab (.coin v.rid false (P.keep (v.len + 1) m (.coin false))) = some b ∧
          o = P.expand false b
        else if P.Linked ∧ v.len + 1 = P.tied + 3 then ∃ b, Tp'.tab (.coin v.rid true (P.keep (v.len + 1) m (.coin true))) = some b ∧
          o = P.expand true b
        else o = 0) ∧
      (∀ j, if v.len + 1 = P.tied + 4 ∧ j ∈ P.dealers then
        ∃ h, Grown Tp'.tab v.now j ((P.keep (v.len + 1) m).part j) (parts (P.layers j)) h (z j) else z j = 0) ∧
      let w : G.View := ⟨v.rid, v.steps ++ [(⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.1.2, o, z⟩, a.1.1)]⟩
      some v' = if (v.len + 1 ≤ P.depth ∧ ¬ P.test (v.len + 1) (P.pub (P.replies w.seen))) ∨
        (j ∈ P.preparers ∧ ∃ c, ∃ i < (P.blocks c).length, v.len + 1 = P.depth + i + 1 ∧
            Meets (G.ring c).node (P.coins (v.len + 1) a.1.2 c).2) then none
        else some w := by
    have tail : ∀ (o : G.Expansion) (T : Tape G), (some v', Tp') ∈ (lawWith (tape X) (lift (
        (if v.len + 1 = P.tied + 4 then trees call P v.now (P.keep (v.len + 1) m) P.dealers.toList else pure 0) >>= fun z =>
          let w : G.View := ⟨v.rid, v.steps ++ [(⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.1.2, o, z⟩, a.1.1)]⟩
          pure (if (v.len + 1 ≤ P.depth ∧ ¬ P.test (v.len + 1) (P.pub (P.replies w.seen))) ∨
            (j ∈ P.preparers ∧ ∃ c, ∃ i < (P.blocks c).length, v.len + 1 = P.depth + i + 1 ∧
            Meets (G.ring c).node (P.coins (v.len + 1) a.1.2 c).2) then none
            else some w))) T).support → ∃ z : G.H → ℕ → G.K.Λ, Grows T.tab Tp'.tab ∧
        (∀ j, if v.len + 1 = P.tied + 4 ∧ j ∈ P.dealers then
          ∃ h, Grown Tp'.tab v.now j ((P.keep (v.len + 1) m).part j) (parts (P.layers j)) h (z j) else z j = 0) ∧
        let w : G.View := ⟨v.rid, v.steps ++ [(⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.1.2, o, z⟩, a.1.1)]⟩
        some v' = if (v.len + 1 ≤ P.depth ∧ ¬ P.test (v.len + 1) (P.pub (P.replies w.seen))) ∨
          (j ∈ P.preparers ∧ ∃ c, ∃ i < (P.blocks c).length, v.len + 1 = P.depth + i + 1 ∧
            Meets (G.ring c).node (P.coins (v.len + 1) a.1.2 c).2) then none
          else some w := fun o T hr => by
      have grows := lift_grows hr
      rw [mem_lift_bind] at hr
      obtain ⟨z, hz, hr⟩ := hr
      obtain ⟨e₁, rfl⟩ := Prod.mk.inj (mem_lift_pure.1 hr)
      refine ⟨z.1, grows, fun j => ?_, e₁⟩
      by_cases k : v.len + 1 = P.tied + 4
      · rw [if_pos k] at hz
        simpa only [k, true_and, Finset.mem_toList] using mem_trees hz j
      · rw [if_neg k] at hz
        rw [if_neg fun h => k h.1, mem_lift_pure.1 hz]; rfl
    by_cases c₁ : P.Linked ∧ v.len + 1 = P.tied + 1
    · rw [if_pos c₁, bind_map_left] at hr
      obtain ⟨o, ho, hr⟩ := mem_lift_bind.1 hr
      obtain ⟨z, g, t, w⟩ := tail (P.expand false o.1) o.2 (by split_ifs at hr ⊢ <;> exact hr)
      exact ⟨_, z, (lift_grows ho).trans g, by rw [if_pos c₁]; exact ⟨_, g _ _ (mem_lift_call ho), rfl⟩, t, w⟩
    rw [if_neg c₁] at hr
    by_cases c₂ : P.Linked ∧ v.len + 1 = P.tied + 3
    · rw [if_pos c₂, bind_map_left] at hr
      obtain ⟨o, ho, hr⟩ := mem_lift_bind.1 hr
      obtain ⟨z, g, t, w⟩ := tail (P.expand true o.1) o.2 (by split_ifs at hr ⊢ <;> exact hr)
      exact ⟨_, z, (lift_grows ho).trans g, by rw [if_neg c₁, if_pos c₂]; exact ⟨_, g _ _ (mem_lift_call ho), rfl⟩, t, w⟩
    · rw [if_neg c₂] at hr
      obtain ⟨z, g, t, w⟩ := tail 0 a.2 (by split_ifs at hr ⊢ <;> exact hr)
      exact ⟨0, z, g, by rw [if_neg c₁, if_neg c₂], t, w⟩
  obtain ⟨o, z, g, coin, tree, w⟩ := key
  dsimp only at w
  split at w
  · cases w
  rename_i pass
  obtain rfl := Option.some.inj w
  have len : View.len ⟨v.rid, v.steps ++ [(⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.1.2, o, z⟩, a.1.1)]⟩ = v.len + 1 := View.len_snoc ..
  refine ⟨.step (hl.mono ((lift_grows ha).trans g)) lt rd (g _ _ (mem_lift_call ha)) coin tree, rfl, len, ?_, fun y hy ho => ?_,
    fun k => ?_, fun hp cl c i hi k => ?_⟩
  · simp [View.upto, View.len]
  · rw [len] at hy
    rw [Program.reply, hy, step_snoc]
    exact by_contra fun ne => own ⟨y, hy, ho, ne⟩
  · rw [len] at k ⊢
    exact by_contra fun ne => pass (.inl ⟨k, ne⟩)
  · have k' : P.depth + i + 1 ≤ v.len + 1 := by simpa [View.seen, View.len] using k
    rcases k'.eq_or_lt with e' | lt'
    · rw [e', step_snoc]
      exact fun mt => pass (.inr ⟨hp, c, i, hi, e'.symm, mt⟩)
    · rw [step_snoc_le _ _ (by omega)]
      exact cl c i hi (by simp only [View.seen, List.length_map, View.len] at *; omega)

end SeedEngine.Proof.Game
