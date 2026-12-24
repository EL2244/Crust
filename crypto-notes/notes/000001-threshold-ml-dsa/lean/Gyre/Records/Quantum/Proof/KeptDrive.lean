import Gyre.Records.Quantum.Proof.KeptStep
/-! # The invariant along each move but a dealing -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid leaves_mono leaves_bind_all)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {enc : Use × Digest → Bytes}
  {m : Mem p π} {l l' : Log p π} {α β : Type}
theorem slot_snoc {σ : Drawn p π} {P a} (h : ¬ P a) : Drawn.slot (σ ++ [a]) P = σ.slot P := by
  unfold Drawn.slot
  congr 1; funext b
  refine decide_eq_decide.2 (exists_congr fun x => and_congr_left fun q => ?_)
  rcases lt_or_ge b.val σ.length with c | c
  · rw [List.getElem?_append_left c]
  · rw [List.getElem?_append_right c, List.getElem?_eq_none c]
    exact iff_of_false (fun e => h (List.mem_singleton.1 (List.mem_of_getElem? e) ▸ q)) nofun
theorem get_snoc {γ : Type} {L : List γ} {a y : γ} {n : ℕ} (h : (L ++ [a])[n]? = some y) : L[n]? = some y ∨ n = L.length ∧ y = a := by
  rcases lt_or_ge n L.length with c | c
  · exact .inl ((List.getElem?_append_left c).symm.trans h)
  · have := (List.getElem?_eq_some_iff.1 h).1
    rw [List.getElem?_append_right c] at h
    exact .inr ⟨by simp at this; omega, List.mem_singleton.1 (List.mem_of_getElem? h)⟩
/-- A signature, or none for a corrupt party. -/
theorem W.signs_any (i t) {b Q} (h : i ∈ p.C → Q none b l) (h' : i ∉ p.C → ∀ σ, Q σ { b with signed := (i, t) :: b.signed } l) :
    W T z ν inlaid m (use (.sign i t)) b l Q := by
  by_cases hi : i ∈ p.C
  · unfold W walk use; rw [serve_call]
    simp only [hostC, service, serveWith, if_pos hi]
    exact h hi
  · exact .sign hi _ (h' hi)
variable [Inhabited π.kem.EK] (S : Sound T z ν inlaid enc m l) (he : Function.Injective enc) (hz : Apart z) (mat : Rho → Vec 6 Fq → List Fq)
  (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
include S hz
/-- A new link key leaves the links that can be read. -/
theorem Sound.lasting (h : m.state.seeds.length < π.slots) (i u o) {b : Book p.N π}
    (e : b.shown = ⟨_, h⟩ :: m.book.shown ∧ b.wraps = m.book.wraps) :
    Lasting z m.state.seeds m.book (m.state.seeds ++ [(i, u, o, (z.kem ⟨_, h⟩).1)]) b := fun a j v c ek r q => by
  have old {P} {s : Slot π} (k : m.state.seeds.slot P = some s) (hP : ∀ x, P x → x.2.2.2 = ek) : (z.kem ⟨_, h⟩).1 ≠ ek := fun e' => by
    obtain ⟨x, hx, px⟩ := slot_some k
    cases hz.1 (e'.trans ((S.kem hx).trans (hP x px)).symm)
    simp at hx
  have ne : (z.kem ⟨_, h⟩).1 ≠ ek := by
    unfold linkOf at q
    split at q
    · exact old ‹_› fun _ => And.left
    · exact old ‹_› fun _ => And.left
    · unfold wrapOf at q
      split at q
      · cases q
      · rename_i k; exact fun e' => k ⟨_, by rw [S.shown]; exact lt_irrefl _, e'⟩
  unfold linkOf at q ⊢
  rw [slot_snoc fun k => ne k.1, slot_snoc fun k => ne k.1]
  split at q
  · exact q
  · exact q
  · unfold wrapOf at q ⊢
    split at q
    · cases q
    · rename_i n; rw [if_neg fun ⟨c, hc, k⟩ => n ⟨c, fun s => hc (e.1 ▸ List.mem_cons_of_mem _ s), k⟩, e.2]; exact q
theorem w_draw (i label origin old f t ids) : W T z ν inlaid m (drive enc mat Γ H E z.public (.draw i label origin old f t ids) m.state) m.book l
    fun y b' l' => Post T z ν inlaid enc m y.2 b' l' := by
  unfold drive
  refine .gives (gives_purposeOf _ _ _ _ _ _) fun l₁ a₁ => ?_
  split
  swap
  · exact .pure (Post.same S a₁)
  rename_i h
  generalize hu : T.hash (.purpose label origin (parentV T old) f t ids) = u at h ⊢
  refine (W.key (Q := fun ek b' l' => ek = (z.kem ⟨_, h.2.2⟩).1 ∧ b' = { m.book with shown := ⟨_, h.2.2⟩ :: m.book.shown } ∧ l' = l₁) _
    ⟨rfl, rfl, rfl⟩).bind fun ek b₁ l₂ ⟨e₁, e₂, e₃⟩ => ?_
  subst e₁ e₂ e₃
  refine (W.signOn enc h.1.1 _ _ (Q := fun _ b' l' => Post T z ν inlaid enc m
    { m.state with seeds := m.state.seeds ++ [(i, u, old.map (·.1), (z.kem ⟨_, h.2.2⟩).1)] } b' l') fun σ l₃ a₃ => ?_).bind fun _ _ _ q => .pure q
  have af := a₁.trans a₃
  refine .inr ((and_iff_left_of_imp fun G => ?_).2 ⟨S.lasting hz h.2.2 _ _ _ ⟨rfl, rfl⟩, List.prefix_append _ _, fun x q => ⟨x, q, .refl x⟩,
    List.prefix_refl _, fun _ => id, fun _ => id, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩)
  refine S.grow G af (fun _ _ => .inl) (fun a ha => (List.mem_cons.1 ha).elim (fun e => .inr ?_) .inl) ⟨fun n a q => ?_, ?_, fun c => ?_⟩
    (S.shelved G af.1.subset rfl) (fun _ => .inl) (fun _ => .inl) fun _ => .inl rfl
  · subst e; exact ⟨h.1.1, _, _, rfl, u, _, _, a₃.2.1 _ rfl, List.mem_append_right _ (List.mem_singleton_self _)⟩
  · rcases get_snoc q with q | ⟨rfl, rfl⟩
    · exact (S.seeds n a q).mono af.1.subset
    · refine ⟨h.1.1, ⟨h.2.2, rfl⟩, label, origin, parentV T old, f, t, ids, hu ▸ af.2.1 _ (.inl (.inl rfl)), h.1.2, ?_⟩
      cases old with
      | none => rfl
      | some y => exact ⟨y.2, af.2.1 _ (.inl (.inr ⟨y, rfl, rfl⟩))⟩
  · exact List.pairwise_append.2 ⟨S.once, List.pairwise_singleton _ _, fun a ha c hc => List.mem_singleton.1 hc ▸ h.2.1 a ha⟩
  · show c ∈ _ :: m.book.shown ↔ c.val < (m.state.seeds ++ [_]).length
    rw [List.mem_cons, S.shown, List.length_append, List.length_singleton, Fin.ext_iff]; dsimp only; omega
include he
omit hz in
theorem w_start (i job c links) : W T z ν inlaid m (drive enc mat Γ H E z.public (.start i job c links) m.state) m.book l
    fun y b' l' => Post T z ν inlaid enc m y.2 b' l' := by
  unfold drive
  refine .gives (gives_enlist enc _ _ i job _ links) fun l₁ a₁ => W.or_clash fun hc => ?_
  split
  swap
  · exact .pure (Post.same S a₁)
  rename_i d s hd
  split
  · exact .pure (Post.same S a₁)
  rename_i hn
  have sub : dutyA T (m.state.disk.map (·.1)) i job (c.seated z.public) ⊆ if (dutyV T z enc m.book (m.state.disk.map (·.1)) i job
      (c.seated z.public) links).isSome then dutyA T (m.state.disk.map (·.1)) i job (c.seated z.public) else ∅ := by
    obtain ⟨_, q, -⟩ := Option.bind_eq_some_iff.1 hd
    rewrite [q]; exact fun _ => id
  obtain ⟨hi, hj, -, task, mem, cov, slot, holds, new⟩ := S.enlist he a₁ hc (seated_sheet _ c) sub hd
  refine (W.closed _ (Q := fun _ b' l' => b' = m.book ∧ l' = l₁) fun _ => ⟨rfl, rfl⟩).bind fun e _ _ ⟨e₁, e₂⟩ => ?_
  subst e₁ e₂
  refine .gives (.ask _) fun l₃ a₃ => (W.signOn enc hi _ _ (Q := fun σ b' l' =>
    After T l₃ l' {.hello d.task (num d.who.com i) (ν m.state.procs.length) e.1} ∧ b' = { m.book with
      signed := (i, enc (.hello, T.hash (.hello d.task (num d.who.com i) (ν m.state.procs.length) e.1))) :: m.book.signed })
    fun σ l' a => ⟨a, rfl⟩).bind fun σ _ l₄ ⟨a₄, e₄⟩ => .pure ?_
  subst e₄
  have af := (a₁.trans a₃).trans a₄
  have s₁ := (a₃.trans a₄).1.subset
  refine .inr ((and_iff_left_of_imp fun G => ?_).2 ⟨.of_eq ⟨rfl, rfl⟩, List.prefix_refl _, fun x h => ⟨x, List.mem_append_left _ h, .refl x⟩,
    List.prefix_refl _, fun _ => id, fun _ => id, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩)
  refine S.grow G af (fun n y h => (get_snoc h).imp id ?_) (fun a ha => (List.mem_cons.1 ha).elim (fun e => .inr ?_) .inl)
    (S.seeded af.1.subset rfl rfl) (S.shelved G af.1.subset rfl) (fun _ => .inl) (fun _ => .inl) fun _ => .inl rfl
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨hi, not_not.1 hn, rfl⟩, task.mono s₁, mem, cov, slot, ?_, fun a ha j hj' hC => ?_, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
    · dsimp only
      rw [hj]
      cases job with
      | keygen _ => rfl
      | sign a w B => exact holds a (.inl ⟨w, B, rfl⟩)
      | reshare a _ => exact holds a (.inr ⟨_, rfl⟩)
    · obtain ⟨u, v, h₁, h₂⟩ := new a _ (hj.symm.trans ha) j hj' hC
      exact ⟨u, v, h₁.mono s₁, h₂⟩
  · subst e
    exact ⟨hi, _, _, rfl, _, List.mem_append_right _ (List.mem_singleton_self _), rfl, af.2.1 _ (.inr rfl)⟩
theorem w_receive (j who key c links sid V gifts n) :
    W T z ν inlaid m (drive enc mat Γ H E z.public (.receive j who key c links sid V gifts n) m.state) m.book l
      fun y b' l' => Post T z ν inlaid enc m y.2 b' l' := by
  unfold drive
  refine .gives (gives_welcome enc _ _ j _ key _ links sid V gifts n) fun l₁ a₁ => W.or_clash fun hc => ?_
  split
  swap
  · exact .pure (Post.same S a₁)
  rename_i a ha
  rw [ha, if_pos (by rfl)] at a₁
  refine .gives (gives_got a j _ _ sid V) fun l₂ a₂ => ?_
  split
  swap
  · exact .pure (Post.same S (a₁.trans a₂))
  rename_i v hv
  obtain ⟨hj, mem, -, fit, -, N, cov, -, -, -, sub, root, ft, held⟩ := S.arrival he a₁ hc (seated_sheet _ c) (fun _ => id) ha
  have got (i) : (gotV T z ν inlaid m a j (who.seated z.public).com (c.seated z.public).com sid V i).isSome → (a.gifts i).isSome := by
    rw [gotV, Option.isSome_map]; exact id
  obtain ⟨i, hi, hC⟩ := pick_giver fit (fun i hi => sub i (got i (mem_filter.1 hi).2)) hv
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (got i (mem_filter.1 hi).2)
  obtain ⟨x, hx, e₁, e₂, e₃, e₄, -, e₅, e₆, gave, -⟩ := S.giver he a₁ hc (seated_sheet _ who) (seated_sheet _ c) (fun _ => id) ha hz hC hg
  obtain ⟨b, hb, rfl⟩ := hx.batch
  have pj : a.held.party = j := by rw [held]
  refine .map (.map (.signOn enc (pj ▸ hj) _ _ fun σ l₃ a₃ => ?_))
  have af := (a₁.trans a₂).trans a₃
  have s₁ := (a₂.trans a₃).1.subset
  by_cases hc' : Clash l₃
  · exact .inl hc'
  refine Post.stores S af ⟨rfl, rfl, List.prefix_append _ _, fun _ => id, .of_eq ⟨rfl, rfl⟩⟩
    (fun t ht => (List.mem_cons.1 ht).elim (fun e => .inr ?_) .inl) fun G => S.shelve G af hc' rfl ?_
  · subst e; exact ⟨pj ▸ hj, _, _, rfl, trivial⟩
  · rw [held] at e₅ e₆ ⊢
    exact ⟨hj, mem, N.mono s₁, cov, x, hx.1, b, hb, V, _, af.2.1 _ (.inl (.inl (.inl (.inr (.inr (.inr rfl)))))),
      af.2.1 _ (.inl (.inl (.inl (.inr (.inl rfl))))), .inr ⟨⟨_, _, e₁⟩, gave.2.1, e₃.symm, e₄.symm, e₅, e₆, e₂ ▸ fit⟩⟩
theorem w_drive (mv : Move p π) (hd : ∀ n M a o, mv = .deal n M a o → m.state.procs[n]? = none)
    (hn : ∀ n, mv = .release n → noted z Γ H E m mv = m) :
    W T z ν inlaid m (drive enc mat Γ H E z.public mv m.state) m.book l fun y b' l' => Post T z ν inlaid enc m y.2 b' l' := by
  have r := After.refl (T := T) l
  have same (o : Sent p π) : W T z ν inlaid m (pure (o, m.state)) m.book l fun y b' l' => Post T z ν inlaid enc m y.2 b' l' := .pure (Post.same S r)
  by_cases hs : (∃ i label origin old f t ids, mv = .draw i label origin old f t ids) ∨ (∃ i job c links, mv = .start i job c links) ∨
      ∃ j who key c links sid V gifts n, mv = .receive j who key c links sid V gifts n
  · rcases hs with ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    exacts [w_draw S hz mat Γ H E .., w_start S he mat Γ H E .., w_receive S he hz mat Γ H E ..]
  unfold drive
  split
  · exact (hs (.inl ⟨_, _, _, _, _, _, _, rfl⟩)).elim
  · rename_i i d
    refine .map (.signs_any i _ (fun _ => Post.same S r) fun hi σ => Post.signs S r ⟨rfl, rfl, rfl, fun _ => id, .of_eq ⟨rfl, rfl⟩⟩ fun a ha => ?_)
    refine (List.mem_cons.1 ha).elim (fun e => .inr ?_) .inl
    subst e; exact ⟨hi, _, _, rfl, trivial⟩
  · rename_i i d key t
    split
    · exact same _
    refine .gives (.hash _) fun l₁ a₁ => W.bind (P := fun _ b' l' => Post T z ν inlaid enc m
      { m.state with approved := (i, d, key, t) :: m.state.approved } b' l') (.gives (.hash _) fun l₂ a₂ => ?_)
      fun _ _ _ h => .pure h
    refine .signs_any i _ (fun _ => Post.signs S (a₁.trans a₂) ⟨rfl, rfl, rfl, List.subset_cons_self _ _, .refl _ _⟩ fun _ => .inl) fun hi σ =>
      Post.signs S (a₁.trans a₂) ⟨rfl, rfl, rfl, List.subset_cons_self _ _, .of_eq ⟨rfl, rfl⟩⟩ fun a ha => ?_
    refine (List.mem_cons.1 ha).elim (fun e => .inr ?_) .inl
    subst e
    exact ⟨hi, _, _, rfl, key.1, key.2, t, _, a₂.1.subset (a₁.2.1 _ rfl), a₂.2.1 _ rfl, List.mem_cons_self⟩
  · exact (hs (.inr (.inl ⟨_, _, _, _, rfl⟩))).elim
  · exact (hs (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))).elim
  · exact same _
  · rename_i n t x hx
    split
    · refine .last ((Gives.hash _).map _) fun l₁ a₁ => ?_
      have F := S.procs n x hx
      exact Post.touch S a₁ hx ⟨rfl, rfl, List.prefix_refl _, List.subset_cons_self _ _, .refl _ _⟩ (fun _ => .inl)
        (fun G => S.shelved G a₁.1.subset rfl) (.refl x) (fun h => (F.idle h).2) F.objected F.keys F.keyed ⟨fun _ => id, fun _ _ _ => .inl⟩ id id
        (fun V h => ⟨F.seen V h, F.dealers V h⟩) fun d hd => .inr ⟨t, Option.some.inj hd ▸ a₁.2.1 _ rfl, List.mem_cons_self⟩
    · exact same _
  · rename_i hx
    exact absurd ((hd _ _ _ _ rfl).symm.trans hx) (by simp)
  · rename_i x _ _ _ _ _ _ _ _ hx
    cases hb : x.batch with
    | none => exact same _
    | some b => exact w_step S he hz mat Γ H E hx hb _ fun k e => by subst e; exact hn k rfl
  · exact same _
omit S he hz [Inhabited π.kem.EK] in
theorem gives_sieve (b) (mv : Move p π) : ∃ mv' A, Gives T z ν inlaid m b (sieve Γ H E m mv) mv' A ∧ (∀ n M a o, mv' = .deal n M a o → mv' = mv) ∧
    (∀ n τ, mv = .disclose n τ → ∃ τ', mv' = .disclose n τ') ∧ ∀ n, mv' = .release n → mv' = mv := by
  unfold sieve
  split
  · split
    · split
      · exact ⟨_, _, .pure _, fun _ _ _ _ _ => rfl, fun _ _ h => ⟨_, h⟩, fun _ _ => rfl⟩
      · split
        · exact ⟨_, _, (gives_vouching _ _ _).map _, by simp⟩
        · exact ⟨_, _, (Gives.each fun i => gives_sharing _ _ _ _ _).map _, by simp⟩
        · exact ⟨_, _, (Gives.hash _).map _, by simp⟩
        · exact ⟨_, _, .pure _, fun _ _ _ _ _ => rfl, fun _ _ h => ⟨_, h⟩, fun _ _ => rfl⟩
    · exact ⟨_, _, .pure _, fun _ _ _ _ _ => rfl, fun _ _ h => ⟨_, h⟩, fun _ _ => rfl⟩
  · exact ⟨_, _, .pure _, fun _ _ _ _ _ => rfl, fun _ _ h => ⟨_, h⟩, fun _ _ => rfl⟩
omit he hz in
/-- A process discloses only after its vote, which halts it. -/
theorem w_disclose (n τ) : W T z ν inlaid m (drive enc mat Γ H E z.public (.disclose n τ) m.state) m.book l fun y _ l' =>
    Clash l' ∨ (y.1.keys ≠ [] → ∀ x ∈ m.state.procs[n]?, x.halted = true) := by
  unfold drive
  cases hx : m.state.procs[n]? with
  | none => simp only [Move.proc, hx]; exact .pure (.inr (by simp))
  | some x =>
    have F := S.procs n x hx
    simp only [Move.proc, hx]
    cases hb : x.batch with
    | none => exact .pure (.inr (by simp))
    | some b =>
      simp only [Option.elim_some, step]
      refine .gives (.hash _) fun l₁ a₁ => .gives (gives_valid enc _ _ _ _) fun l₂ a₂ => .pure (or_iff_not_imp_left.2 fun hc k y hy => ?_)
      cases hy
      split at k
      · rename_i h
        obtain ⟨u, V, a, h₁, h₂⟩ := F.halts b hb _ h.1
        obtain ⟨e₁, -, -, e₂⟩ := Node.statement.inj (same hc (a₂.1.subset (a₁.1.subset h₁)) (a₂.1.subset (a₁.2.1 _ rfl)))
        exact h₂ e₁ e₂
      · exact (k rfl).elim
end Gyre.Records.Typed.Lifted
