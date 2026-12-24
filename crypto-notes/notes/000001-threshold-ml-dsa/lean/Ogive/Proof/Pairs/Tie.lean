import Ogive.Proof.Pairs.TieCode
import Ogive.Proof.Shared.MarksSteps
/-! # Named cells are draws -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Finset Function Common Common.Hop
open scoped ENNReal
namespace Named
variable {slots : Bool} {Γ : Setting} {α : Type} {A : Mat} {s : Pair}
abbrev Cells (slots : Bool) (Γ : Setting) := Tab (Cell.Ans (slots := slots) (Γ := Γ))
abbrev hashOf (y : Bytes) : OnCells slots Γ Out := cell (.base (.inl y))
abbrev flatLaw (_ : Bytes) : PMF Out := unif Out
/-- Both tables of the hash of FIPS 204 agree, and each other cell outside the log is new. -/
structure Laid (l : List (Cell slots Γ)) (T : Cells slots Γ) (T' : Tab fun _ : Bytes => Out) : Prop where
  hash : ∀ y, T (.base (.inl y)) = T' y
  new : ∀ c, (∀ y, c ≠ .base (.inl y)) → c ∉ l → T c = none
variable {l : List (Cell slots Γ)} {T : Cells slots Γ} {T' : Tab fun _ : Bytes => Out}
theorem Laid.more (h : Laid l T T') (c : Cell slots Γ) : Laid (c :: l) T T' := ⟨h.hash, fun x f n => h.new x f fun m => n (List.mem_cons_of_mem _ m)⟩
theorem hashes_alike (p : P α) (h : Laid l T T') :
    Under₂ (lazyT (Cell.law A) (p.via hashOf) T) (lazyT flatLaw p T') fun r r' => r.1 = r'.1 ∧ Laid l r.2 r'.2 := by
  induction p generalizing T T' with
  | ret a => exact .pure ⟨rfl, h⟩
  | draw q k ih => exact .same q fun b => ih b h
  | ask y k ih =>
    have e : (Prog.ask y k : P α).via (hashOf (slots := slots) (Γ := Γ)) = .ask (Cell.base (.inl y)) fun o => (k o).via hashOf := rfl
    rw [e]
    cases c : T' y with
    | some o => rw [lazyT_ask_some _ ((h.hash y).trans c), lazyT_ask_some _ c]; exact ih o h
    | none =>
      rw [lazyT_ask_none _ ((h.hash y).trans c), lazyT_ask_none _ c]
      refine .same (unif Out) fun o => ih o ⟨fun z => ?_, fun x f n => (update_of_ne (f y) _ _).trans (h.new x f n)⟩
      by_cases e : z = y
      · subst e; rw [Moment.upd_self, Moment.upd_self]
      · rw [Moment.upd_ne e, Moment.upd_ne fun k => e (by cases k; rfl)]; exact h.hash z
theorem drawn_alike {c : Cell slots Γ} (f : ∀ y, c ≠ .base (.inl y)) (n : c ∉ l) (h : Laid l T T') (j : c.Ans → α) {μ : PMF α} (e : μ = (c.law A).map j) :
    Under₂ (lazyT (Cell.law A) (j <$> cell c) T) (lazyT flatLaw (sample μ) T') fun r r' => r.1 = r'.1 ∧ Laid (c :: l) r.2 r'.2 := by
  have a : lazyT (Cell.law A) (j <$> cell c) T = (c.law A).bind fun v => .pure (j v, update T c (some v)) :=
    lazyT_ask_none (ν := Cell.law A) (z := c) _ (h.new c f n)
  have b : lazyT flatLaw (sample μ) T' = (c.law A).bind fun v => .pure (j v, T') := by rw [e]; exact PMF.bind_map ..
  rw [a, b]
  refine .same _ fun v => .pure ⟨rfl, fun y => (update_of_ne (f y).symm _ _).trans (h.hash y), fun x g m => ?_⟩
  exact (update_of_ne (fun k : x = c => m (k ▸ List.mem_cons_self ..)) _ _).trans (h.new x g fun k => m (List.mem_cons_of_mem _ k))
theorem lazyT_drawn {β : Type} (μ : PMF α) (m : α → β) : lazyT flatLaw (sample (μ.map m)) T' = (lazyT flatLaw (sample μ) T').map fun r => (m r.1, r.2) := by
  show (μ.map m).bind (fun b => PMF.pure (b, T')) = (μ.bind fun b => PMF.pure (b, T')).map _
  rw [PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext fun b => (PMF.pure_map (fun r : α × Tab fun _ : Bytes => Out => (m r.1, r.2)) (b, T')).symm)
theorem lazyT_sure {β : Type} (j : Unit → β) : lazyT flatLaw (j <$> sample (pure ())) T' = .pure (j (), T') := PMF.pure_bind () fun x => lazyT flatLaw (.ret (j x)) T'
theorem via_steer (t : Vec 6 Fq) (mu : Bytes) (w : Vec 6 Fq) (y : Vec 5 ℤ) : (Γ.ρ.steer (.pairs slots) (Common.call : Bytes → P Out) A t mu w y).via hashOf =
    Γ.ρ.steer (.pairs slots) (hashOf (slots := slots) (Γ := Γ)) A t mu w y := by
  simp only [Row.steer, Row.pickOn, Common.via_bind, via_each, Common.via_map, Common.via_pure, via_call]
theorem each_lone (μ : PMF Pair) : (each 3 fun g : Fin 3 => if g ∈ ({0} : Finset (Fin 3)) then μ else pure 0) = μ.map (update (0 : Fin 3 → Pair) 0) := by
  simp only [each, Finset.mem_singleton, if_true, Fin.succ_ne_zero, if_false, pure_bind]
  refine congrArg μ.bind (funext fun y => congrArg pure (funext fun g => ?_))
  fin_cases g <;> rfl
/-- Only the first nonce of an attempt is in use. -/
def Lone (σ : Core.State (model slots Γ)) : Prop := ∀ e ∈ σ.attempts, ∀ y w, e.2.2 = .complete y w → ∑ g, y g = y 0
theorem Lone.set {σ : Core.State (model slots Γ)} (h : Lone σ) (n : ℕ) {x : Core.Stage} (e : ∀ y w, x = .complete y w → ∑ g, y g = y 0) (m : List Bytes) :
    Lone ({ σ with attempts := σ.attempts.set n ((), (), x), placed := m } : Core.State (model slots Γ)) :=
  fun z k => (List.mem_or_eq_of_mem_set k).elim (h z) fun c => c ▸ e
theorem host_stays (x : Low slots Γ) (σ : Deep slots Γ) : Leaves (fun r => σ.2 <:+ r.2.2) (host A s x σ) := by
  obtain ⟨σ, l⟩ := σ
  cases x with
  | hash y => exact leaves_map _ fun _ => List.suffix_rfl
  | deal r => show l <:+ (ite _ _ _ : _ × Deep slots Γ).2.2; split_ifs <;> exact List.suffix_rfl
  | toss => show l <:+ (ite _ _ _ : _ × Deep slots Γ).2.2; split_ifs <;> exact List.suffix_rfl
  | complete =>
    simp only [host]; split
    exacts [leaves_map _ fun _ => List.suffix_cons .., List.suffix_rfl]
  | place =>
    simp only [host]; split
    · split_ifs
      · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
          (List.suffix_cons ..).trans (List.suffix_cons ..)
      · exact List.suffix_rfl
    · exact List.suffix_rfl
  | release => exact List.suffix_rfl
  | cell c => exact leaves_map _ fun _ => List.suffix_cons ..
theorem place_alike {σ : Core.State (model slots Γ)} (h : Laid l T T') (o : Lone σ) (pid S j pid' d₁ κ k n mu) :
    Leaves (fun r => ¬ r.2.2.Nodup) (host A s (.place pid S j pid' d₁ κ k n mu) (σ, l)) ∨
    Under₂ (lazyT (Cell.law A) (host A s (.place pid S j pid' d₁ κ k n mu) (σ, l)) T) (lazyT flatLaw (Core.answer (sampled slots Γ) A s (.place n mu) σ) T')
      fun r r' => r.1.1 = r'.1.1 ∧ r.1.2.1 = r'.1.2 ∧ Laid r.1.2.2 r.2 r'.2 ∧ Lone r.1.2.1 := by
  simp only [host, Core.answer]
  rcases e : σ.key with _ | r
  · exact .inr (.pure ⟨rfl, rfl, h, o⟩)
  rcases e' : σ.attempts[n]? with _ | ⟨⟨⟩, ⟨⟩, _ | ⟨y, w⟩ | _ | _⟩ <;> try exact .inr (.pure ⟨rfl, rfl, h, o⟩)
  dsimp only
  split_ifs with c
  swap
  · exact .inr (.pure ⟨rfl, rfl, h, o⟩)
  by_cases old : Cell.own (.shf pid' S d₁ κ k) ∈ l ∨ Cell.own (.str pid S (.accept j)) ∈ l
  · refine .inl (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ m => ?_)
    have m := List.nodup_cons.1 m
    exact old.elim (List.nodup_cons.1 m.2).1 fun k => m.1 (List.mem_cons_of_mem _ k)
  rw [not_or] at old
  have one : ∑ g, y g = y 0 := o _ (List.mem_of_getElem? e') y w rfl
  refine .inr ?_
  rw [lazyT_bind, lazyT_bind]
  refine (drawn_alike (c := .own (.shf pid' S d₁ κ k)) nofun old.1 h id (PMF.map_id _).symm).bind ?_
  rintro ⟨u, T₁⟩ ⟨_, T₁'⟩ ⟨rfl, h₁⟩
  rw [lazyT_bind, lazyT_bind]
  refine Under₂.bind (Rel := fun r r' => r.1 = r'.1 ∧ Laid (.own (.shf pid' S d₁ κ k) :: l) r.2 r'.2) ?_ ?_
  · cases u with
    | none => exact .pure ⟨rfl, h₁⟩
    | some u =>
      have := hashes_alike (A := A) (Γ.ρ.steer (.pairs slots) (Common.call : Bytes → P Out) A (image A s + image A r) mu w u) h₁
      rw [via_steer] at this; exact this
  rintro ⟨p, T₂⟩ ⟨_, T₂'⟩ ⟨rfl, h₂⟩
  rw [lazyT_bind, lazyT_bind]
  refine Under₂.bind (Rel := fun r r' => r.1 = r'.1 ∧ Laid (.own (.str pid S (.accept j)) :: .own (.shf pid' S d₁ κ k) :: l) r.2 r'.2) ?_ ?_
  · cases p with
    | none =>
      have : lazyT flatLaw (sample (pure false : PMF Bool)) T₂' = .pure (false, T₂') := PMF.pure_bind ..
      exact this ▸ .pure ⟨rfl, h₂.more _⟩
    | some p => exact drawn_alike (c := .own (.str pid S (.accept j))) nofun (by simp [old.2]) h₂ _ rfl
  rintro ⟨b, T₃⟩ ⟨_, T₃'⟩ ⟨rfl, h₃⟩
  refine .pure ⟨rfl, by rw [one]; rfl, h₃, ?_⟩
  refine e ▸ o.set n (fun _ _ k => ?_) _
  split at k <;> cases k
theorem host_alike {σ : Core.State (model slots Γ)} (h : Laid l T T') (o : Lone σ) {x : Low slots Γ} (f : Fair x) :
    Leaves (fun r => ¬ r.2.2.Nodup) (host A s x (σ, l)) ∨
    Under₂ (lazyT (Cell.law A) (host A s x (σ, l)) T) (lazyT flatLaw ((erase A x).serve (Core.answer (sampled slots Γ) A s) σ) T')
      fun r r' => r.1.1 = r'.1.1 ∧ r.1.2.1 = r'.1.2 ∧ Laid r.1.2.2 r.2 r'.2 ∧ Lone r.1.2.1 := by
  cases x with
  | hash y =>
    refine .inr ?_
    rw [show (erase A (.hash y)).serve (Core.answer (sampled slots Γ) A s) σ = (·, σ) <$> Common.call y from serve_call .., host, lazyT_map, lazyT_map]
    exact .map ((hashes_alike (Common.call y) h).mono fun _ _ c => ⟨c.1, rfl, c.2, o⟩)
  | deal r =>
    refine .inr ?_
    rw [show (erase A (.deal r)).serve (Core.answer (sampled slots Γ) A s) σ = Core.answer (sampled slots Γ) A s (.deal r) σ from serve_call ..]
    simp only [host, Core.answer]
    split_ifs <;> exact .pure ⟨rfl, rfl, h, o⟩
  | toss =>
    refine .inr ?_
    rw [show (erase A .toss).serve (Core.answer (sampled slots Γ) A s) σ = Core.answer (sampled slots Γ) A s (.toss ()) σ from serve_call ..]
    simp only [host, Core.answer]
    by_cases c : σ.key.isSome ∧ σ.attempts.length < Γ.Qa
    · rw [if_pos c, if_pos (show σ.key.isSome ∧ σ.attempts.length < (model slots Γ).cap from c)]
      refine fun F F' u => le_of_le_of_eq (Under₂.pure (b := ((some (), { σ with attempts := List.append σ.attempts [((), (), .tossed)] }), T')) ?_ F F' u)
        (congrArg (avg · F') (lazyT_sure fun x => (some x, ({ σ with attempts := List.append σ.attempts [((), x, .tossed)] } : Core.State (model slots Γ)))).symm)
      refine ⟨rfl, rfl, h, fun e m => (List.mem_append.1 m).elim (o e) fun m => ?_⟩
      rw [List.mem_singleton.1 m]; nofun
    · rw [if_neg c, if_neg (show ¬ (σ.key.isSome ∧ σ.attempts.length < (model slots Γ).cap) from c)]; exact .pure ⟨rfl, rfl, h, o⟩
  | complete pid S j n off =>
    rw [show (erase A (.complete pid S j n off)).serve (Core.answer (sampled slots Γ) A s) σ = Core.answer (sampled slots Γ) A s (.complete n off) σ
      from serve_call ..]
    simp only [host, Core.answer]
    rcases e' : σ.attempts[n]? with _ | ⟨⟨⟩, ⟨⟩, _ | _ | _ | _⟩ <;> try exact .inr (.pure ⟨rfl, rfl, h, o⟩)
    dsimp only
    by_cases old : Cell.nonce pid S j ∈ l
    · exact .inl (leaves_map _ fun _ m => (List.nodup_cons.1 m).1 old)
    refine .inr ?_
    have k := drawn_alike (A := A) (c := .nonce pid S j) nofun old h id (PMF.map_id _).symm
    rw [id_map] at k
    rw [lazyT_map, lazyT_bind, show (each 3 fun g => if g ∈ (model slots Γ).hidden () then (sampled slots Γ).nonce A else pure 0) = _ from each_lone _,
      lazyT_drawn, PMF.bind_map]
    refine k.bind ?_
    rintro ⟨y, T₁⟩ ⟨_, T₁'⟩ ⟨rfl, h₁⟩
    have v : (fun g : Fin 3 => if g ∈ (model slots Γ).hidden () then Γ.ρ.value (image A (update (0 : Fin 3 → Pair) 0 y g)) else 0) =
        update (0 : Fin 3 → Γ.ρ.Value) 0 (Γ.ρ.value (image A y)) := by
      funext g; fin_cases g <;> simp [model]
    refine .pure ⟨congrArg some v.symm, congrArg (fun v => ({ σ with
      attempts := σ.attempts.set n ((), (), .complete (update 0 0 y) ((model slots Γ).sum A () () off v)) } : Core.State (model slots Γ))) v.symm, h₁, o.set n (fun _ _ k => ?_) _⟩
    cases k; simp [Fin.sum_univ_three]
  | place pid S j pid' d₁ κ k n mu =>
    rw [show (erase A (.place pid S j pid' d₁ κ k n mu)).serve (Core.answer (sampled slots Γ) A s) σ = Core.answer (sampled slots Γ) A s (.place n mu) σ
      from serve_call ..]
    exact place_alike h o ..
  | release n =>
    rw [show (erase A (.release n)).serve (Core.answer (sampled slots Γ) A s) σ = Core.answer (sampled slots Γ) A s (.release n) σ from serve_call ..]
    refine .inr (.pure ⟨?_, rfl, h, o⟩)
    rcases σ.attempts[n]? with _ | ⟨_, _, _ | _ | _ | _⟩ <;> rfl
  | cell c =>
    by_cases old : c ∈ l
    · exact .inl (leaves_map _ fun _ m => (List.nodup_cons.1 m).1 old)
    refine .inr ?_
    rw [show (erase A (.cell c)).serve (Core.answer (sampled slots Γ) A s) σ = (·, σ) <$> sample (c.law A) from rfl, host, lazyT_map, lazyT_map]
    have k := drawn_alike (A := A) (c := c) (fun y e => f y (e ▸ rfl)) old h id (PMF.map_id _).symm
    rw [id_map] at k
    exact .map (k.mono fun _ _ c => ⟨c.1, rfl, c.2, o⟩)
theorem verdict_le (a : Rho × Mat) (o : Forgery) {σ : Core.State (model slots Γ)} (h : Laid l T T') :
    lazy (Cell.law a.2) (verdict a s o (σ, l)) T true ≤ lazy flatLaw (σ.key.elim (pure false) fun r =>
      (· && decide ((model slots Γ).check r s)) <$> Core.forged Common.call (.of a (Core.vector a.2 s r)) σ.placed o) T' true := by
  unfold verdict
  rcases σ.key with _ | r
  · exact le_rfl
  let p : P (Prop × Bytes) := do pure (← accepts Common.call 55 (.of a (Core.vector a.2 s r)) o.1 o.2, ← digest Common.call (.of a (Core.vector a.2 s r)) o.1)
  have k := hashes_alike (A := a.2) p h (fun x => indB (decide (x.1.1 ∧ x.1.2 ∉ σ.placed ∧ (model slots Γ).check r s ∧ l.Nodup)))
    (fun x => indB (decide (x.1.1 ∧ x.1.2 ∉ σ.placed) && decide ((model slots Γ).check r s))) fun x x' c => by
      rw [c.1]; unfold indB; split_ifs with b b'
      · exact le_rfl
      · simp only [decide_eq_true_eq] at b; simp [b.1, b.2.1, b.2.2.1] at b'
      · exact zero_le
      · exact le_rfl
  refine le_of_eq_of_le ?_ (k.trans_eq ?_)
  · rw [← avg_true, show avg (lazyT (Cell.law a.2) (p.via hashOf) T) _ = avg (lazy (Cell.law a.2)
      ((fun x => decide (x.1 ∧ x.2 ∉ σ.placed ∧ (model slots Γ).check r s ∧ l.Nodup)) <$> p.via hashOf) T) indB by rw [lazy_map, lazy_eq_map, avg_map, avg_map]; rfl]
    simp only [p, Common.via_bind, via_accepts', via_digest', via_call, Common.via_pure, _root_.map_bind, map_pure]; rfl
  · rw [← avg_true, show avg (lazyT flatLaw p T') _ = avg (lazy flatLaw
      ((fun x => decide (x.1 ∧ x.2 ∉ σ.placed) && decide ((model slots Γ).check r s)) <$> p) T') indB by rw [lazy_map, lazy_eq_map, avg_map, avg_map]; rfl]
    simp only [p, Core.forged, Option.elim_some, _root_.map_bind, map_pure]
end Named
open Named in
theorem tie : Tie := by
  intro slots Γ 𝒜 a s
  have e : (Named.game a s).chance (fun _ => 𝒜 a) = (Game.on (Cell.law a.2) (pure ((), ((⟨none, [], []⟩, []) : Deep slots Γ))) (Named.host a.2 s)
      (Named.verdict a s)).chance fun _ => Named.whole a (𝒜 a) := by
    rw [Named.game, chance_on, chance_on]
    simp only [play, Named.whole, pure_bind, serve_map, serve_serve_pair, bind_map_left, Functor.map_map]
  have e' : (coreAt slots Γ a s).chance (fun _ => front 𝒜 a) = (Game.on flatLaw (pure ((), (⟨none, [], []⟩ : Core.State (model slots Γ))))
      (fun x σ => (erase a.2 x).serve (Core.answer (sampled slots Γ) a.2 s) σ) fun o σ => σ.key.elim (pure false) fun r =>
        (· && decide ((model slots Γ).check r s)) <$> Core.forged Common.call (.of a (Core.vector a.2 s r)) σ.placed o).chance
      fun _ => Named.whole a (𝒜 a) := by
    rw [coreAt, chance_on, chance_on, ← (tied_whole 𝒜 a).2]
    simp only [play, serve_via]
  rw [e, e']
  refine chance_le_until (ok := Fair) (fun u => ¬ u.2.Nodup) (fun u T t T' => u.1 = t ∧ Laid u.2 T T' ∧ Lone u.1)
    (fun x u n => Post.leaves_imp (host_stays x u) fun r c m => n (m.sublist c.sublist)) (fun o u T n => ?_) (fun o u T t T' r => ?_)
    (fun x u T t T' f r => ?_) (tied_whole 𝒜 a).1 ⟨rfl, ⟨fun _ => rfl, fun _ _ _ => rfl⟩, nofun⟩
  · have l : Leaves (· = false) (Named.verdict a s o u) := by
      unfold Named.verdict
      rcases u.1.key with _ | r
      · rfl
      · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => decide_eq_false fun c => n c.2.2.2
    rw [lazy_eq_map, PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
    rintro ⟨r, hr, c⟩
    simpa [c] using leaves_of_path l r hr
  · obtain ⟨rfl, h, -⟩ := r
    exact verdict_le a o h
  · obtain ⟨rfl, h, o⟩ := r
    exact host_alike h o f
end Ogive.Pairs.Sym
