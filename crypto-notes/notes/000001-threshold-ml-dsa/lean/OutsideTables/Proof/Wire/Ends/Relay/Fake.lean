import OutsideTables.Proof.Wire.Ends.Relay.Reads

/-! # The made-up messages on two hosts -/
noncomputable section
namespace OutsideTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (coupled_binds coupled_maps coupled_seq)
open MoulinTables (Name Fp)
variable {p : Profile} {R : Rings p} {Q τ σ : Type} {A : Q → Type} (o : (z : Own R) → z.Val) (C : Finset p.Helper) (Cs : Finset p.Holder)

/-! ## Values -/
abbrev Sets (R : Rings p) := (z : Oracle R) → Option z.Val
def restOf (W : Desk R) (l : Label R) : l.Msg :=
  let z := homes (R := R) l.listing.signers l.position
  term (fun k => let z := z k.group; let kits := ((W.book.orders z.batch).map (·.kits)).getD 0
    (k.grid R).weigh (R.senders z k) ∅ fun a => if a ∈ C then ((W.naming z.batch).points a).packed kits z a k else o (.rows z) a k) 0 0 l
theorem restOf_congr {W W' : Desk R} {l l' : Label R} (h : Like W W' l) (n : ∀ l₀, l ≠ .list l₀) (e : l'.position = l.position) :
    restOf o C W l' = restOf o C W' l' := by
  obtain ⟨a₁, a₂⟩ := h.2.1 _ (.inl rfl) n
  obtain ⟨b₁, b₂⟩ := h.2.1 _ (.inr rfl) n
  rw [← e] at a₁ a₂ b₁ b₂
  unfold restOf
  refine congrArg (term · 0 0 l') (funext fun k => ?_)
  have key (a : p.Helper) : ((W.naming 0).points a).toKeyPart = ((W'.naming 0).points a).toKeyPart := congrFun h.1 a
  cases k <;> simp only [Kind.group, homes, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Home.batch, a₁, a₂, b₁, b₂]
  all_goals
    refine congrArg _ (funext fun a => if_congr Iff.rfl (congrArg _ (funext fun s => ?_)) rfl)
    simp only [Mine.vectors, key a]
/-- The sum of Answer and the values set over `G`, once the release `z` has shown. -/
def shut (set : Sets R) (n : Name) (part : p.Helper → R.Tok × (Bool → R.K)) (r : p.Place → R.Tok × (Bool → R.K)) (r' : Vec 5 Fq)
    (u : p.Place → R.Tok × (Bool → R.K)) (z : Option (Vec 5 Fq)) : (p.Place → R.Tok × (Bool → R.K)) × Sets R :=
  let a := p.keeper (.attempt n); let H := univ.filter (a · ∉ C)
  let u := fun t => (if t ∈ H then (u t).1 else 0, (u t).2); let κ (t) := (u t).1 + (part (a t)).1
  let b := z.isSome; let y := o (.gifts n)
  let w (t : p.Place) : Wrap R := if t ∈ H then readOf o set (.wrap n (a t) (κ t)) else 0
  let under (t) := ∑ t' ∈ H, (w t' t b - (y (a t')).2.1 t b)
  let u := fun t => ((u t).1, if t ∈ H then (u t).2 else update (u t).2 b (under t)); let κ' (t) := (u t).2 b - under t + (part (a t)).2 b
  let set : Sets R := H.toList.foldl (fun s t => update s (.show n (a t) b (κ' t)) (some ((y (a t)).2.2 b))) set
  (u - r, match z, H.toList with
    | some z, t₀ :: ts => update set (.cover n (a t₀) (κ t₀) (κ' t₀)) (some (z - r' - o (.ahead n) - ∑ l ∈ p.wide n \ C, (y l).1 -
        (ts.map fun t => (readOf o set (.cover n (a t) (κ t) (κ' t)) : Vec 5 Fq)).sum))
    | _, _ => set)
theorem foldl_put {γ : Type} (M : Notes R) (z : γ → Oracle R) (v : (x : γ) → (z x).Val) (l : List γ) :
    l.foldl (fun M t => M.put (z t) (v t)) M = { M with set := l.foldl (fun s t => update s (z t) (some (v t))) M.set } := by
  induction l generalizing M with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih]; rfl

variable {o} {G : (x : Q ⊕ Own R) → τ → PMF (Two A Own.Val x × τ)} (h : Owns o G)
include h
theorem law_rest (W : Desk R) (l : Label R) (t : τ) : lawWith G (rest C W l) t = .pure (restOf o C W l, t) := by
  rw [rest, lawWith_seq, law_eachOf t (v := fun g => o (.rows (homes (R := R) l.listing.signers l.position g))) fun g => law_mine h t _, PMF.pure_bind,
    lawWith_pure]; rfl
theorem law_covers (M : Notes R) (n : Name) (a : p.Place → p.Helper) (κ : p.Place → R.Tok) (κ' : p.Place → R.K) (ts : List p.Place) (t : τ) :
    lawWith G (ts.mapM (β := Vec 5 Fq) fun x => M.read (.cover n (a x) (κ x) (κ' x))) t =
      .pure (ts.map fun x => (readOf o M.set (.cover n (a x) (κ x) (κ' x)) : Vec 5 Fq), t) := law_mapM t (fun x => law_read h M t (.cover n (a x) (κ x) (κ' x))) ts
theorem law_closing (W : Desk R) (M : Notes R) (l i c v v' e u) (f : σ → Making R Q A (Option (Vec 5 Fq) × σ)) (s : σ) (t : τ) :
    let n := (l.at i).attempt; let e' : R.L × R.K := ∑ j ∈ l.signers \ Cs, M.sent (.open l i c v') j + restOf o C W (.open l i c v')
    let r : p.Place → R.Tok × (Bool → R.K) := restOf o C W (.answer l i c v' e)
    lawWith G (closing C Cs W M l i c v v' e u f s) t = if ¬ (v' = v ∧ e.1 = e'.1) then .pure ((u, M, s), t) else
      if e.2 ≠ e'.2 then .pure (((fun t => (if t ∈ univ.filter (p.keeper (.attempt n) · ∉ C) then (u t).1 else 0, (u t).2)) - r, M, s), t) else
      (lawWith G (f s) t).map fun x => let y := shut o C M.set n ((W.naming n.unpair.1).token n) r (restOf o C W (.respond l i c v')) u x.1.1
        ((y.1, { M with set := y.2 }, x.1.2), x.2) := by
  intro n e' r
  rw [closing, lawWith_seq, law_rest C h, PMF.pure_bind, lawWith_seq, law_rest C h, PMF.pure_bind]
  dsimp only
  by_cases a : ¬ (v' = v ∧ e.1 = e'.1)
  · exact (congrArg (lawWith G · t) (if_pos a)).trans (if_pos a).symm
  refine (congrArg (lawWith G · t) (if_neg a)).trans (.trans ?_ (if_neg a).symm)
  by_cases b : e.2 ≠ e'.2
  · exact (congrArg (lawWith G · t) (if_pos b)).trans (if_pos b).symm
  refine (congrArg (lawWith G · t) (if_neg b)).trans (.trans ?_ (if_neg b).symm)
  rw [lawWith_seq, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun ⟨⟨z, s⟩, t⟩ => ?_)
  dsimp only
  rw [lawWith_seq, law_mine h, PMF.pure_bind, lawWith_seq, law_eachOf t (v := fun x => if x ∈ univ.filter (p.keeper (.attempt n) · ∉ C) then
    readOf o M.set (.wrap n (p.keeper (.attempt n) x) ((if x ∈ univ.filter (p.keeper (.attempt n) · ∉ C) then (u x).1 else 0) +
      ((W.naming n.unpair.1).token n (p.keeper (.attempt n) x)).1)) else 0) fun x => by
      split_ifs
      exacts [law_read h M t _, rfl], PMF.pure_bind, foldl_put]
  simp only [shut, comp_apply]
  generalize (univ.filter (p.keeper (.attempt n) · ∉ C)).toList = L
  rcases z with _ | z
  · rfl
  rcases L with _ | ⟨t₀, ts⟩
  · rfl
  dsimp only
  rw [lawWith_seq, law_covers h, PMF.pure_bind, lawWith_seq, law_rest C h, PMF.pure_bind, lawWith_seq, law_mine h, PMF.pure_bind]
  rfl
omit h

theorem fakePair : FakePair := by
  intro p R C Cs Q Q' τ τ' σ σ' A A' o G G' W W' M I j l e e' v v' f f' s s' t t' Φ h h' like he hv φ hf
  by_cases sent : j ∈ M.who l
  · simp only [fake, if_pos sent, lawWith_pure]
    exact .pure ⟨rfl, rfl, φ, by rw [insert_eq_of_mem sent, update_eq_self]⟩
  simp only [fake, if_neg sent, lawWith_sample_seq]
  refine coupled_binds _ fun u _ => ?_
  by_cases all : (l.listing.signers \ Cs).erase j ⊆ M.who l
  swap
  · simp only [if_neg all, pure_bind, lawWith_pure]
    exact .pure ⟨rfl, rfl, φ, rfl⟩
  have last : Last Cs M j l := ⟨sent, all⟩
  simp only [if_pos all, lawWith_seq, lawWith_map, PMF.bind_map]
  refine coupled_seq (Rel := fun a b => a.1.1 = b.1.1 ∧ Φ (a.1.2.2, a.2) (b.1.2.2, b.2) ∧
    ∃ S, a.1.2.1 = { M with image := I, set := S } ∧ b.1.2.1 = { M with set := S }) ?_ ?_
  swap
  · rintro ⟨⟨m, _, s⟩, t⟩ ⟨⟨_, _, s'⟩, t'⟩ ⟨rfl, φ, S, rfl, rfl⟩
    exact .pure ⟨rfl, rfl, φ, rfl⟩
  cases l with
  | list l =>
    obtain rfl := he last ⟨_, rfl⟩
    have n : W.naming l.coin.unpair.1 = W'.naming l.coin.unpair.1 := like.2.2
    simp only [lawWith_seq, law_mine h, law_mine h', PMF.pure_bind, lawWith_pure, foldl_put, n]
    exact .pure ⟨rfl, φ, _, rfl, rfl⟩
  | mask l i c =>
    obtain rfl := hv last (.inl ⟨_, _, _, rfl⟩)
    simp only [lawWith_map, law_rest C h, law_rest C h', PMF.pure_map, restOf_congr o C (l' := .mask l i c) like nofun rfl]
    exact .pure ⟨rfl, φ, _, rfl, rfl⟩
  | «open» l i c w => exact .pure ⟨rfl, φ, _, rfl, rfl⟩
  | respond l i c w =>
    simp only [lawWith_map, law_mine h, law_mine h', PMF.pure_map]
    exact .pure ⟨rfl, φ, _, rfl, rfl⟩
  | answer l i c w y =>
    obtain rfl := hv last (.inr ⟨_, _, _, _, _, rfl⟩)
    have n : W.naming (l.at i).attempt.unpair.1 = W'.naming (l.at i).attempt.unpair.1 := (like.2.1 _ (.inl rfl) nofun).2
    dsimp only
    rw [law_closing C Cs h, law_closing C Cs h']
    simp only [restOf_congr o C (l' := .open l i c w) like nofun rfl, restOf_congr o C (l' := .answer l i c w y) like nofun rfl,
      restOf_congr o C (l' := .respond l i c w) like nofun rfl, n]
    split_ifs with a b
    · exact .pure ⟨rfl, φ, _, rfl, rfl⟩
    · obtain rfl := a.1
      refine Coupled.map ((hf last ⟨_, _, _, _, rfl⟩).mono (fun x x' ⟨e₁, e₂⟩ => ?_) le_rfl le_rfl)
      exact ⟨by rw [e₁], e₂, _, rfl, by rw [e₁]⟩
    · exact .pure ⟨rfl, φ, _, rfl, rfl⟩

theorem pair_each {Q' τ' β : Type} {A' : Q' → Type} {G : (x : Q ⊕ Own R) → τ → PMF (Two A Own.Val x × τ)}
    {G' : (x : Q' ⊕ Own R) → τ' → PMF (Two A' Own.Val x × τ')} {n : ℕ} {f : Fin n → Making R Q A β} {f' : Fin n → Making R Q' A' β} {t t'}
    (e : ∀ i, ∃ μ : PMF β, lawWith G (f i) t = μ.map (·, t) ∧ lawWith G' (f' i) t' = μ.map (·, t')) :
    ∃ μ : PMF (Fin n → β), lawWith G (each n f) t = μ.map (·, t) ∧ lawWith G' (each n f') t' = μ.map (·, t') := by
  induction n with
  | zero => exact ⟨.pure Fin.elim0, by rw [PMF.pure_map]; rfl, by rw [PMF.pure_map]; rfl⟩
  | succ n ih =>
    obtain ⟨μ, a, a'⟩ := e 0
    obtain ⟨ν, b, b'⟩ := ih fun i => e i.succ
    refine ⟨μ.bind fun x => ν.map (Fin.cons x), ?_, ?_⟩
    · simp only [each, lawWith_seq, a, PMF.bind_map, PMF.map_bind, comp_def, b, lawWith_pure, PMF.map_comp]; rfl
    · simp only [each, lawWith_seq, a', PMF.bind_map, PMF.map_bind, comp_def, b', lawWith_pure, PMF.map_comp]; rfl
theorem pair_bind {Q' τ' β γ γ' : Type} {A' : Q' → Type} {G : (x : Q ⊕ Own R) → τ → PMF (Two A Own.Val x × τ)}
    {G' : (x : Q' ⊕ Own R) → τ' → PMF (Two A' Own.Val x × τ')} {n : ℕ} {f : Fin n → Making R Q A β} {f' : Fin n → Making R Q' A' β} {t t'}
    {k : (Fin n → β) × τ → PMF γ} {k' : (Fin n → β) × τ' → PMF γ'} {Rel : γ → γ' → Prop}
    (e : ∀ i, ∃ μ : PMF β, lawWith G (f i) t = μ.map (·, t) ∧ lawWith G' (f' i) t' = μ.map (·, t')) (c : ∀ g, Coupled Rel 1 0 (k (g, t)) (k' (g, t'))) :
    Coupled Rel 1 0 ((lawWith G (each n f) t).bind k) ((lawWith G' (each n f') t').bind k') := by
  obtain ⟨μ, a, a'⟩ := pair_each e
  rw [a, a', PMF.bind_map, PMF.bind_map]
  exact coupled_binds μ fun g _ => c g

theorem handPair : HandPair := by
  intro p R C Cs Q Q' τ τ' A A' o G G' W W' M I a b x t t' h h' hd im
  have rows {Q τ : Type} {A : Q → Type} {G : (x : Q ⊕ Own R) → τ → PMF (Two A Own.Val x × τ)} (h : Owns o G) (t : τ) :
      lawWith G (each p.most fun t => if R.κ * t < x.kits then rowsOf (.kits b t) a else pure 0) t = .pure (fun i : Fin p.most =>
        if R.κ * i < x.kits then (fun k => if k.group = (Home.kits (p := p) b i).group ∧ a ∈ R.senders (.kits b i) k then o (.rows (.kits b i)) a k else 0) else 0, t) :=
    law_eachOf t fun i => by split_ifs; exacts [law_rowsOf h t _ _, rfl]
  have seals {Q τ : Type} {A : Q → Type} {G : (x : Q ⊕ Own R) → τ → PMF (Two A Own.Val x × τ)} (h : Owns o G) (t : τ) :
      lawWith G (each p.most fun i => if i < x.coins then (· a) <$> mine (.seals (nameOf b i)) else pure 0) t =
        .pure (fun i : Fin p.most => if i < x.coins then o (.seals (nameOf b i)) a else 0, t) :=
    law_eachOf t fun i => by
      split_ifs
      · rw [lawWith_map, law_mine h, PMF.pure_map]
      · rfl
  have macs {Q τ : Type} {A : Q → Type} {G : (x : Q ⊕ Own R) → τ → PMF (Two A Own.Val x × τ)} (h : Owns o G) (t : τ) (s) :
      lawWith G (each p.N fun j => if j ∈ x.signers \ Cs then mine (.mac b a j s) else pure 0) t =
        .pure (fun j => if j ∈ x.signers \ Cs then o (.mac b a j s) else 0, t) :=
    law_eachOf t fun j => by split_ifs; exacts [law_mine h t _, rfl]
  rw [handing, handing, lawWith_seq, lawWith_seq]
  refine pair_bind (fun i => ?_) fun g => ?_
  swap
  · simp only [lawWith_seq, rows h, rows h', seals h, seals h', macs h, macs h', PMF.pure_bind, lawWith_pure]
    exact .pure ⟨rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  by_cases c : i < x.attempts
  swap
  · exact ⟨.pure 0, by rw [if_neg c, PMF.pure_map]; rfl, by rw [if_neg c, PMF.pure_map]; rfl⟩
  simp only [if_pos c, lawWith_seq, law_rowsOf h, law_rowsOf h', law_mine h, law_mine h', PMF.pure_bind, lawWith_sample, PMF.bind_map, lawWith_pure,
    comp_def, hd, im i c]
  exact ⟨(unif (Vec 6 Fq)).map _, by rw [PMF.map_comp, ← PMF.bind_pure_comp]; rfl, by rw [PMF.map_comp, ← PMF.bind_pure_comp]; rfl⟩

end OutsideTables.Wire.Ends
