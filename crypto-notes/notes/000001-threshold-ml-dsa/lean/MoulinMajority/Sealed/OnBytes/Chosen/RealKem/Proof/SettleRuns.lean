import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.SettleInv
/-! # The moves of the books keep what they know -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Settle.Wider
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open MoulinMajority.Sealed.OnBytes.Settle (Shows shows_party modeX tabling Draws owned rest Exit reply_cases Settled settled)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type} {k : Kern G} {s s' : St G}

theorem Wider.trans {s'' : St G} (h : Wider s s') (h' : Wider s' s'') : Wider s s'' :=
  ⟨h'.tables.trans h.tables, h.len.trans h'.len, fun c u => (h'.runs c (u.trans_le h.len)).trans (h.runs c u), h'.tab.trans h.tab, h'.eat.trans h.eat, h'.flow.trans h.flow,
    fun x f => h.free x (h'.free x f), fun x f => h'.streams x (h.streams x f), fun x f => h'.dithers x (h.dithers x f)⟩
theorem Still₀.wider (h : Still₀ s s') : Wider s s' := by
  obtain ⟨⟨w, z⟩, u', γ, d⟩ := s'
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, le_rfl, fun _ _ => rfl, rfl, rfl, rfl, fun _ => id, fun _ => id, fun _ => id⟩
theorem tc_online (x : OnlineMove G) : Tc (move (.online x)) s fun _ => Still₀ s := tc_move (fun _ _ _ e => by cases e) (ends_online x s.z)
theorem tc_late : Tc lateRuns s fun _ => Still₀ s := .map _ (tc_online _)
theorem tc_stores : Tc stores s fun _ => Still₀ s := .map _ (tc_online _)
theorem Still₀.trans {s'' : St G} (h : Still₀ s s') (h' : Still₀ s' s'') : Still₀ s s'' := ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩
def New (t : Task G) (j : Party G) (a : PrepRun G) : Prop := a.party = j ∧ a.transcript = ⟨t, []⟩ ∧ (∀ k, a.own.1.named k = none) ∧ a.log ≠ [] ∧
  ∀ κ ∈ a.wait, ∀ r l, Shows t j (κ r l)
def Begun (t : Task G) (L : List (Party G)) (s : St G) (l : List (Party G × (ℕ ⊕ ℕ))) (s' : St G) : Prop :=
  Wider s s' ∧ s'.γ = s.γ ∧ (∀ j c, (j, .inl c) ∈ l → j ∈ L ∧ s.z.1.runs.length ≤ c ∧ t.Ok ∧ ∃ a ∈ s'.z.1.runs[c]?, New t j a) ∧
    ∀ j j' c, (j, .inl c) ∈ l → (j', .inl c) ∈ l → j = j'
/-- The dictionary notes the task t for the new runs, and nothing else. -/
def Noted (t : Task G) (s : St G) (l : List (Party G × (ℕ ⊕ ℕ))) (s' : St G) : Prop := (∃ x, s'.d = { s.d with tasks := x }) ∧
  (∀ c < s.z.1.runs.length, s'.d.tasks.lookup c = s.d.tasks.lookup c) ∧ ∀ j c, (j, .inl c) ∈ l → s'.d.tasks.lookup c = some t
abbrev startOne (t : Task G) (j : Party G) : Deeds G (Party G × (ℕ ⊕ ℕ)) := (fun c => (j, c.elim (.inr 0) Sum.inl)) <$> deed (.start j t)
theorem tr_starting (t j) : Tr (startOne t j) s fun y s' => (Begun (s.d.task false t) [j] s [y] s' ∧ Noted t s [y] s') ∧ ∀ c, y.2 = .inl c → c < s'.z.1.runs.length := by
  refine .map _ (tr_deed _ ?_)
  simp only [Step.translate]
  split_ifs
  swap; · exact .ret ⟨⟨⟨.refl, rfl, fun _ _ m => by simp at m, fun _ _ _ m => by simp at m⟩, ⟨_, rfl⟩, fun _ _ => rfl, fun _ _ m => by simp at m⟩, nofun⟩
  generalize s.d.task false t = t'
  refine (tc_move (fun _ _ _ e => by cases e) (ends_look s.z)).bind fun c s₁ _ ⟨⟨e₁, w₁⟩, u₁, g₁⟩ => (tc_move (fun _ _ _ e => by cases e) (ends_start j t' s₁.z)).bind fun _ s₂ _ ⟨w₂, u₂, g₂⟩ =>
    (tc_move (fun _ _ _ e => by cases e) (ends_look s₂.z)).bind fun c' s₃ _ ⟨⟨e₃, w₃⟩, u₃, g₃⟩ => .ret ?_
  dsimp only at e₁ e₃ w₁ w₂ w₃
  have g : s₃.γ = s.γ := g₃.trans (g₂.trans g₁)
  have u : s₃.u = s.u := u₃.trans (u₂.trans u₁)
  rw [w₁] at w₂
  obtain w | ⟨ok, -, tb, a, rs, n⟩ := w₂
  · rw [if_neg (by rw [e₁, e₃, w]; exact lt_irrefl _)]
    exact ⟨⟨⟨Still₀.wider ⟨w₃.trans w, u, g⟩, g, fun _ _ m => by simp at m, fun _ _ _ m => by simp at m⟩, ⟨_, rfl⟩, fun _ _ => rfl, fun _ _ m => by simp at m⟩, nofun⟩
  have ln : s₂.z.1.runs.length = s.z.1.runs.length + 1 := by rw [rs]; simp
  rw [if_pos (by rw [e₁, e₃, ln]; omega), e₁]
  dsimp only [Option.elim]
  refine ⟨⟨⟨⟨by rw [w₃, tb], by rw [w₃, ln]; omega, fun c h => by rw [w₃, rs, List.getElem?_append_left h], by rw [g], by rw [g], by rw [g], by rewrite [u]; exact fun _ => id,
    by rewrite [u]; exact fun _ => id, by rewrite [u]; exact fun _ => id⟩, g, fun j' c m => ?_, fun _ _ _ m m' => by simp at m m'; rw [m.1, m'.1]⟩,
    ⟨_, rfl⟩, fun c h => ?_, fun _ c m => ?_⟩, fun c e => ?_⟩
  · cases List.mem_singleton.1 m
    exact ⟨.head _, le_rfl, ok, a, by rw [w₃, rs]; simp, n⟩
  · rw [List.lookup_cons, beq_false_of_ne h.ne]
  · cases List.mem_singleton.1 m; exact List.lookup_cons_self
  · cases e; rw [w₃, ln]; omega
theorem tr_starts (t) (L : List (Party G)) : Tr (L.mapM (startOne t)) s fun l s' => Begun (s.d.task false t) L s l s' ∧ Noted t s l s' := by
  induction L generalizing s with
  | nil => exact .ret ⟨⟨.refl, rfl, nofun, nofun⟩, ⟨_, rfl⟩, fun _ _ => rfl, nofun⟩
  | cons j L ih =>
    rw [List.mapM_cons]
    refine (tr_starting t j).bind fun y s₁ ⟨⟨⟨w₁, g₁, a₁, _⟩, ⟨x₁, d₁⟩, n₁, m₁⟩, lt⟩ => ih.bind fun l s₂ ⟨⟨w₂, g₂, a₂, b₂⟩, ⟨x₂, d₂⟩, n₂, m₂⟩ => .ret
      ⟨⟨w₁.trans w₂, g₂.trans g₁, fun j' c m => ?_, fun i i' c m m' => ?_⟩, ⟨x₂, by rw [d₂, d₁]⟩, fun c h => (n₂ c (h.trans_le w₁.len)).trans (n₁ c h), fun j' c m => ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · obtain ⟨x₁, x₂, x₃, a, x₄, x₅⟩ := a₁ j' c (.head _)
        exact ⟨by simp [List.mem_singleton.1 x₁], x₂, x₃, a, (w₂.runs c (lt c rfl)).trans x₄, x₅⟩
      · have e : s₁.d.task false t = s.d.task false t := by rw [d₁]; cases t <;> rfl
        obtain ⟨x₁, x₂, x₃⟩ := e ▸ a₂ j' c m
        exact ⟨.tail _ x₁, w₁.len.trans x₂, x₃⟩
    · rcases List.mem_cons.1 m with e | n <;> rcases List.mem_cons.1 m' with e' | n'
      · exact congrArg Prod.fst (e.trans e'.symm)
      · exact absurd (lt c (by rw [← e])) (not_lt.2 (a₂ _ _ n').2.1)
      · exact absurd (lt c (by rw [← e'])) (not_lt.2 (a₂ _ _ n).2.1)
      · exact b₂ _ _ _ n n'
    · rcases List.mem_cons.1 m with rfl | m
      exacts [(n₂ c (lt c rfl)).trans (m₁ _ _ (.head _)), m₂ _ _ m]
theorem Inv.rooted (h : Inv k s) {rid t l} (n : k.roots.lookup rid = none) (b : Begun t (honest (t.parties ∪ t.receivers)) s l s') :
    Inv { k with roots := (rid, t, fun j => (l.lookup j).getD (.inr 0)) :: k.roots } s' := by
  obtain ⟨w, g, a, inj⟩ := b
  have h' := h.wider w fun _ _ m => .inl (g ▸ m)
  have off {y} (u : y ≠ rid) : ((rid, t, fun j => (l.lookup j).getD (.inr 0)) :: k.roots).lookup y = k.roots.lookup y := by
    rw [List.lookup_cons, beq_false_of_ne u]
  have mem {j c} (e : (l.lookup j).getD (.inr 0) = .inl c) : (j, .inl c) ∈ l := by
    rcases x : l.lookup j with _ | y <;> rw [x] at e
    · cases e
    · exact (show y = _ from e) ▸ mem_of_lookup x
  have nb (j) : k.base.lookup (rid, j) = none := Option.eq_none_iff_forall_ne_some.2 fun p m => by
    obtain ⟨_, _, e, -⟩ := h.based _ _ p m; rw [n] at e; cases e
  have lt {j c} (m : (j, Sum.inl c) ∈ l) : c < s'.z.1.runs.length := let ⟨_, _, _, _, e, _⟩ := a j c m; (List.getElem?_eq_some_iff.1 e).1
  refine ⟨h'.below, fun y e => ?_, fun y t' root j c e e' => ?_, fun y t' root j y' t'' root' j' c e e' x x' => ?_, fun y j p m => ?_, h'.eat, h'.opened, h'.failed,
    fun y m => let ⟨t', r, e, z⟩ := h'.flow y m; ⟨t', r, (off fun c => by rw [c, n] at e; cases e).trans e, z⟩⟩
  · exact h'.noroot y ((off fun c => by subst c; simp at e).symm.trans e)
  · rcases lookup_new e with ⟨rfl, x⟩ | ⟨-, e⟩
    · cases x
      obtain ⟨x₁, x₂, x₃, b, x₄, x₅, x₆, x₇, x₈, x₉⟩ := a j c (mem e')
      have hj : j ∈ (t.parties ∪ t.receivers) \ G.corrupt := by simpa only [honest, mem_sort] using x₁
      refine ⟨x₃, (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2, ?_, fun j c e => lt (mem e), b, x₄, x₅, by rw [x₆], fun i _ => x₇ i,
        fun κ m => ⟨x₉ κ m, x₈⟩, fun _ => ⟨by rw [x₆], nb j⟩, fun p m => by rw [nb] at m; cases m⟩
      rw [h'.noroot _ n, w.tables]
      refine Option.eq_none_iff_forall_ne_some.2 fun τ m => absurd (h.below _ (mem_of_lookup m) j c ?_) (not_lt.2 x₂)
      simp only [sidOf, if_pos (mem_sdiff.1 hj).1, e']
    · obtain ⟨b₁, b₂, b₃, b₄, b₅, b, mb, r⟩ := h'.root _ _ _ _ _ e e'
      exact ⟨b₁, b₂, b₃, b₄, b₅, b, mb, { r with }⟩
  · rcases lookup_new e with ⟨q, z⟩ | ⟨-, f⟩ <;> rcases lookup_new e' with ⟨q', z'⟩ | ⟨-, f'⟩
    · cases z; cases z'; rw [q, q', inj _ _ _ (mem x) (mem x')]
    · cases z; exact absurd ((h.root _ _ _ _ _ f' x').2.2.2.2.1 _ _ x') (not_lt.2 (a _ _ (mem x)).2.1)
    · cases z'; exact absurd ((h.root _ _ _ _ _ f x).2.2.2.2.1 _ _ x) (not_lt.2 (a _ _ (mem x')).2.1)
    · exact h.once _ _ _ _ _ _ _ _ _ f f' x x'
  · obtain ⟨t', root, e, e'⟩ := h.based _ _ p m
    exact ⟨t', root, (off fun c => by rw [c, n] at e; cases e).trans e, e'⟩
theorem set_same {A : Type} {l : List A} {c a} (h : l[c]? = some a) : l.set c a = l := by
  obtain ⟨u, rfl⟩ := List.getElem?_eq_some_iff.1 h; exact List.set_getElem_self u
theorem moved_sid {a : PrepRun G} {r} (h : a.transcript.past ≠ []) : (Settle.moved a r).transcript.sid = a.transcript.sid := by
  simp only [Settle.moved, Transcript.sid, List.getLast?_cons_of_ne_nil h]; rfl
theorem settled_wait {w : World G} {c a κ y w' t j} (h : Settled w c a κ y w') (n : a.wait = none) (sh : Shows t j κ) : w'.tables = w.tables ∧ ∃ a', w'.runs = w.runs.set c a' ∧
    a'.party = a.party ∧ a'.transcript = a.transcript ∧ a'.own = a.own ∧ (∀ κ ∈ a'.wait, (∀ r l, Shows t j (κ r l)) ∧ a'.log ≠ []) ∧
    ∀ (c : Fin 64) d, (bodyOf y).seeds c = some d → a'.wait.isSome ∧ j ∈ t.rounders ∧ t.attempts ≠ 0 ∧ d = a.own.2 c := by
  obtain ⟨h₁, a', h₂, h₃, h₄, h₅, ⟨h₆, -, h₇⟩ | ⟨f, κ', o, rfl, h₆, h₇, rfl, h₈⟩⟩ := h
  · refine ⟨h₁, a', h₂, h₃, h₄, h₅, fun κ m => (by rw [h₆, n] at m; cases m), fun c d e => ?_⟩
    cases y with
    | sent b => rw [bodyOf, h₇ b rfl] at e; cases e
    | _ => cases e
  · exact ⟨h₁, a', h₂, h₃, h₄, h₅, fun κ m => by cases h₆.symm.trans m; exact ⟨sh.2, h₇⟩, fun c d e => ⟨by simp [h₆], h₈ ▸ sh.1 o c d e⟩⟩
theorem tc_deal {s₀ : St G} {rid t root i no named} {x : Sown G} {v₀ : Dig} {fl rd : Bool} (e₀ : s = s₀.late (.reply no { nonces := root, sid := rid } ⟨named, 0, ∅⟩)) (h : Inv k s)
    (hf : fl → t.attempts = 0) (hr : rd ↔ i ∈ t.rounders ∧ t.attempts ≠ 0) (e : k.roots.lookup rid = some (t, root)) (e' : root i = .inl no)
    (n : k.dealt.lookup (rid, i) = none) (nm : ∀ j ∉ G.corrupt, named j = none) (xr : x.rid = rid) :
    Tc (move (.reply no { nonces := root, sid := rid } ⟨named, 0, ∅⟩) (some (x, v₀, fl))) s₀ fun y s' => s'.γ.real = s.γ.real ∧
      Inv { k with base := ((rid, i), ⟨no, rd, none, false, none⟩) :: k.base, dealt := ((rid, i), bodyOf y) :: k.dealt } s' := by
  obtain ⟨b₁, b₂, b₃, b₄, b₅, a, ma, r⟩ := h.root _ _ _ _ _ e e'
  obtain ⟨p₀, nb⟩ := r.fresh n
  have sid : (Settle.moved a { nonces := root, sid := rid }).transcript.sid = some (sidOf rid t root) := by simp [Settle.moved, Transcript.sid, p₀, r.task, sidOf]
  have nd : ¬ Draws a := fun d => by rw [Draws, p₀] at d; cases d.1
  have de {y} (z : Dig × Party G) (u : z ≠ (rid, i)) : (((rid, i), y) :: k.dealt).lookup z = k.dealt.lookup z := by rw [List.lookup_cons, beq_false_of_ne u]
  have ne {x salt} (u : x.i = i) (v : x.rid = rid) : ¬ (s.γ.eat (x, salt)).isSome := fun m => by
    obtain ⟨p, m, -⟩ := h.eat x salt m; rw [u, v, nb] at m; cases m
  have no' : (i, rid) ∉ s.γ.opened := fun m => by obtain ⟨p, m, -⟩ := h.opened _ _ m; rw [nb] at m; cases m
  have nf : ¬ (k.failed.lookup (rid, i)).isSome := fun m => by obtain ⟨-, ⟨p, m, -⟩, -⟩ := h.failed _ _ m; rw [nb] at m; cases m
  refine (tc_reply e₀ fun b mb _ => ?_).mono fun y s' _ ⟨u, gr, q⟩ => ⟨gr, ?_⟩
  · cases ma.symm.trans mb
    exact ⟨fun I m z => by cases sid.symm.trans m; rw [xr, ← b₄]; exact z, fun d => (nd d).elim⟩
  have dead {a'} (rs : s'.z.1.runs = s.z.1.runs.set no a') (tb : s'.z.1.tables = s.z.1.tables) (g : Same s.γ s'.γ) (w : a'.wait = none) (p : a'.party = a.party)
      (d : a'.transcript = a.transcript) (o : a'.own = a.own) := h.step (s' := s') (p' := ⟨no, rd, none, false, none⟩) (dealt := ((rid, i), bodyOf y) :: k.dealt)
    e e' u rs g.opened (.inl ⟨tb, g.tab⟩) (fun _ m => .inl (g.flow ▸ m)) rfl (fun _ _ _ => by rw [g.eat]) (fun _ _ u v m => (ne u v (g.eat ▸ m)).elim) de
    ⟨p ▸ r.seat, d ▸ r.task, o ▸ r.named, by simp [w], by simp, fun p m => by
      simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m; exact ⟨rfl, hr, nofun, by simp [w]⟩⟩ (fun _ => .inr w) fun m => (nf m).elim
  obtain ⟨⟨-, ⟨w, z⟩ | ⟨b, mb, w⟩⟩, g⟩ | ⟨b, κ, l, w, v, mb, hw, -, tb, dt, op, se⟩ := q
  · have : a.wait = none := (z a ma).elim id fun z => Option.eq_none_iff_forall_ne_some.2 fun κ m => (r.shows κ m).2 z
    exact dead (a' := a) (by rw [w]; exact (set_same ma).symm) (by rw [w]) g this rfl rfl rfl
  · cases ma.symm.trans mb; exact dead (a' := { a with wait := none }) (by rw [w]) (by rw [w]) g rfl rfl rfl rfl
  cases ma.symm.trans mb
  obtain ⟨c₁, a', c₂, c₃, c₄, c₅, c₆, -⟩ := settled_wait se rfl ((r.shows κ hw).1 ..)
  have eat : s'.γ.eat = s.γ.eat := dt.elim (·.2) fun d => (nd d.1).elim
  have tb := tb _ sid
  refine h.step (a' := a') e e' u (by rw [c₂]; obtain ⟨rfl, -⟩ | ⟨-, _, rfl, -⟩ := tb <;> rfl) op ?_ (fun y m => ?_) rfl (fun _ _ _ => by rw [eat])
    (fun _ _ u v m => (ne u v (eat ▸ m)).elim) de ⟨c₃.trans r.seat, by rw [c₄]; exact r.task, fun j m => ?_, c₆, by simp, fun p m => ?_⟩ (fun m => (no' m).elim) fun m => (nf m).elim
  · rw [c₁]; exact tb.imp (fun ⟨x, _, y, _⟩ => ⟨by rw [x], y⟩) fun ⟨_, τ, x, y, _⟩ => ⟨τ, by rw [x], by rw [y, ← xr]⟩
  · obtain ⟨-, -, -, z⟩ | ⟨-, _, -, -, z⟩ := tb
    exacts [.inl (z ▸ m), (z y m).imp_right fun q => ⟨q.1.trans xr, hf q.2⟩]
  · simp only [c₅, owned, p₀, List.length_nil, if_true, nm j m, ite_self]
  simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m
  refine ⟨rfl, hr, nofun, fun _ => ⟨by rw [c₄]; exact sid, ?_, fun _ _ => by rw [c₄]; simp [owned, Settle.moved, p₀], nofun⟩⟩
  obtain ⟨rfl, x, y, -⟩ | ⟨-, τ, -, y, -⟩ := tb
  · rw [y, ← b₄]; exact x
  · rw [y]; simp [xr]
/-- What the books may do with the dithers that a message of party j shows. -/
def Can (k : Kern G) (s : St G) (j : Party G) (rid : Dig) (y : Message G) : Option (Option (Sown G × Dig)) → Prop
  | some (some o) => (∃ p ∈ k.base.lookup (rid, j), p.drawn = some o) ∧ ∀ (c : Fin 64) d, y.seeds c = some d → ¬ s.u.Free o.1 ∨ ∃ v, s.γ.eat o = some v ∧ v c = d
  | some none => (k.failed.lookup (rid, j)).isSome
  | none => True
theorem tc_feed {s₀ : St G} {j} {p : Base G} {r handed salt} {x : Sown G} (z₀ : s = s₀.late (.reply p.no r ⟨fun _ => none, handed, ∅⟩)) (h : Inv k s) (e₀ : k.base.lookup (x.rid, j) = some p) (xi : x.i = j) (nf : k.failed.lookup (x.rid, j) = none)
    (reg : (s.u.sown.lookup x).isSome ∨ ¬ s.u.Free x) :
    Tc (move (.reply p.no r ⟨fun _ => none, handed, ∅⟩) (some (x, salt, false))) s₀ fun y s' => s'.γ.real = s.γ.real ∧ ∀ load,
      let k' := { k with base := ((x.rid, j), { p with load := load, drawn := some (p.drawn.getD (x, salt)) }) :: k.base }
      Inv k' s' ∧ Can k' s' j x.rid (bodyOf y) (some (some (p.drawn.getD (x, salt)))) := by
  obtain ⟨t, root, e, e'⟩ := h.based _ _ _ e₀
  obtain ⟨b₁, b₂, b₃, b₄, b₅, a, ma, r'⟩ := h.root _ _ _ _ _ e e'
  obtain ⟨-, d₂, d₃, d₄⟩ := r'.base p e₀
  have grp : ∀ y ∈ some (p.drawn.getD (x, salt)), y.1.i = j ∧ y.1.rid = x.rid := fun y m => by
    cases m; rcases z : p.drawn with _ | y
    exacts [⟨xi, rfl⟩, d₃ y z]
  have fr : ¬ k.dealt.lookup (x.rid, j) = none := fun z => by rw [(r'.fresh z).2] at e₀; cases e₀
  have first (w : a.wait.isSome) (d : a.transcript.past.length = 1) : p.drawn = none := Option.eq_none_iff_forall_ne_some.2 fun y m => by
    have := ((d₄ w).2.2.2 y m).1; omega
  have ne {y salt} (u : y.i = j) (v : y.rid = x.rid) (m : (s.γ.eat (y, salt)).isSome) : p.drawn = some (y, salt) ∧ p.rounds := by
    obtain ⟨q, m, z⟩ := h.eat y salt m; rw [u, v] at m; cases e₀.symm.trans m; exact z
  have pos (w : a.wait.isSome) : a.transcript.past ≠ [] := fun z => by have := (d₄ w).1; simp [Transcript.sid, z] at this
  refine (tc_reply z₀ fun b mb w => ?_).mono fun y s' _ ⟨u, gr, q⟩ => ⟨gr, fun load => ?_⟩
  · cases ma.symm.trans mb
    refine ⟨fun I m z => ?_, fun d y my => ?_⟩
    on_goal 2 => cases my; refine ⟨Option.not_isSome_iff_eq_none.1 fun m => ?_, fun m => ?_, ?_⟩
    · rw [moved_sid (pos w), (d₄ w).1] at m; cases m; rw [← b₄]; exact z
    · have := (ne xi rfl m).1; rw [first w d.1] at this; cases this
    · obtain ⟨q, m, z⟩ := h.opened _ _ m
      rw [xi] at m; cases e₀.symm.trans m
      rw [first w d.1] at z; rw [z.resolve_left nofun a ma] at w; cases w
    · have := d.2.1; rw [r'.seat, r'.task] at this
      rw [xi, r'.task]; exact (mem_filter.1 (b₁.1 ((mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 this))))).2
  have dead {a'} (rs : s'.z.1.runs = s.z.1.runs.set p.no a') (tb : s'.z.1.tables = s.z.1.tables) (g : Same s.γ s'.γ) (w : a'.wait = none) (q : a'.party = a.party)
      (d : a'.transcript = a.transcript) (o : a'.own = a.own) := h.step (s' := s') (p' := { p with load := load, drawn := some (p.drawn.getD (x, salt)) }) (dealt := k.dealt)
    e e' u rs g.opened (.inl ⟨tb, g.tab⟩) (fun _ m => .inl (g.flow ▸ m)) rfl (fun _ _ _ => by rw [g.eat]) (fun _ _ u v m => by have := ne u v (g.eat ▸ m); exact ⟨by rw [this.1]; rfl, this.2⟩) (fun _ _ => rfl)
    ⟨q ▸ r'.seat, d ▸ r'.task, o ▸ r'.named, by simp [w], fun z => (fr z).elim, fun p m => by
      simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m; exact ⟨rfl, d₂, grp, by simp [w]⟩⟩ (fun _ => .inr w) fun m => by simp [nf] at m
  obtain ⟨⟨ns, q⟩, g⟩ | ⟨b, κ, l, w, v, mb, hw, -, tb, dt, op, se⟩ := q
  · refine ⟨?_, ⟨_, List.lookup_cons_self, rfl⟩, fun c d z => by cases y <;> first | cases z | exact (ns _ rfl).elim⟩
    obtain ⟨w, z⟩ | ⟨b, mb, w⟩ := q
    · have : a.wait = none := (z a ma).elim id fun z => Option.eq_none_iff_forall_ne_some.2 fun κ m => (r'.shows κ m).2 z
      exact dead (a' := a) (by rw [w]; exact (set_same ma).symm) (by rw [w]) g this rfl rfl rfl
    · cases ma.symm.trans mb; exact dead (a' := { a with wait := none }) (by rw [w]) (by rw [w]) g rfl rfl rfl rfl
  cases ma.symm.trans mb
  have wt : a.wait.isSome := by simp [hw]
  obtain ⟨c₁, a', c₂, c₃, c₄, c₅, c₆, c₇⟩ := settled_wait se rfl ((r'.shows κ hw).1 ..)
  obtain ⟨rfl, -, tab, fl⟩ | ⟨z, -⟩ := tb _ ((moved_sid (pos wt)).trans (d₄ wt).1)
  swap; · have := (d₄ wt).2.1; rw [← b₄, z] at this; cases this
  have key : j ∈ t.rounders → t.attempts ≠ 0 → ¬ s'.u.Free (p.drawn.getD (x, salt)).1 ∨ ∃ v', s'.γ.eat (p.drawn.getD (x, salt)) = some v' ∧ v = nth v' := fun f₁ f₂ => by
    rw [u]
    obtain ⟨⟨nd, rfl⟩ | ⟨d, un⟩, ea⟩ | ⟨d, _, ⟨⟩, v', rfl, ea⟩ := dt
    · rcases z : p.drawn with _ | y
      · exact (nd ⟨(d₄ wt).2.2.1 (d₂.2 ⟨f₁, f₂⟩) z, by rw [r'.seat, r'.task]; exact f₁, by rw [r'.task]; exact f₂⟩).elim
      · rw [ea]; exact ((d₄ wt).2.2.2 y z).2 f₁ f₂
    · rw [first wt d.1]; exact .inl (reg.resolve_left (by simp [un _ rfl]))
    · rw [first wt d.1]; exact .inr ⟨v', by simp [ea], rfl⟩
  refine ⟨h.step (a' := a') e e' u c₂ op (.inl ⟨c₁, tab⟩) (fun _ m => .inl (fl ▸ m)) rfl (fun y salt' n => ?_) (fun y salt' f₁ f₂ m => ?_) (fun _ _ => rfl)
    ⟨c₃.trans r'.seat, by rw [c₄]; exact r'.task, fun i m => ?_, c₆, fun z => (fr z).elim, fun q m => ?_⟩ (fun _ => .inl rfl) fun m => by simp [nf] at m,
    ⟨_, List.lookup_cons_self, rfl⟩, fun c d z => ?_⟩
  · obtain ⟨-, ea⟩ | ⟨-, _, ⟨⟩, v', -, ea⟩ := dt <;> rw [ea]
    exact update_of_ne (fun c => n (by cases c; exact ⟨xi, rfl⟩)) ..
  · obtain ⟨-, ea⟩ | ⟨d, _, ⟨⟩, v', -, ea⟩ := dt <;> rw [ea] at m
    · have := ne f₁ f₂ m; exact ⟨by rw [this.1]; rfl, this.2⟩
    by_cases c : (y, salt') = (x, salt)
    · cases c; exact ⟨by rw [first wt d.1]; rfl, d₂.2 (by have := d.2; rwa [r'.seat, r'.task] at this)⟩
    · rw [update_of_ne c] at m; have := (ne f₁ f₂ m).1; rw [first wt d.1] at this; cases this
  · simp only [c₅, owned, if_neg (List.length_eq_zero_iff.not.2 (pos wt))]; exact r'.named i m
  · simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m
    refine ⟨rfl, d₂, grp, fun _ => ⟨by rw [c₄]; exact (moved_sid (pos wt)).trans (d₄ wt).1, tab ▸ (d₄ wt).2.1, fun _ => nofun, fun y m => ⟨?_, fun f₁ f₂ => ?_⟩⟩⟩
    · have := List.length_pos_iff.2 (pos wt); rw [c₄]; simp only [owned, Settle.moved, List.length_cons]; omega
    · cases m; rw [c₅]; exact key f₁ f₂
  · obtain ⟨-, f₁, f₂, rfl⟩ := c₇ c d z
    exact (key f₁ f₂).imp_right fun ⟨v', x₁, x₂⟩ => ⟨v', x₁, by simp [owned, x₂, nth]⟩
theorem tc_key {s₀ : St G} {j} {p : Base G} {r q v} {x : Sown G} (z₀ : s = s₀.late (.reply p.no r q)) (h : Inv k s) (e₀ : k.base.lookup (x.rid, j) = some p)
    (nr : ¬ p.rounds) : Tc (move (.reply p.no r q) (some (x, v, true))) s₀ fun _ s' => s'.γ.real = s.γ.real ∧ ∀ load,
      Inv { k with base := ((x.rid, j), { p with load := load }) :: k.base } s' := by
  obtain ⟨t, root, e, e'⟩ := h.based _ _ _ e₀
  obtain ⟨b₁, b₂, b₃, b₄, b₅, a, ma, r'⟩ := h.root _ _ _ _ _ e e'
  obtain ⟨-, d₂, d₃, d₄⟩ := r'.base p e₀
  have fr : ¬ k.dealt.lookup (x.rid, j) = none := fun z => by rw [(r'.fresh z).2] at e₀; cases e₀
  have ne {y salt} (u : y.i = j) (v : y.rid = x.rid) (m : (s.γ.eat (y, salt)).isSome) : p.drawn = some (y, salt) ∧ p.rounds := by
    obtain ⟨q, m, z⟩ := h.eat y salt m; rw [u, v] at m; cases e₀.symm.trans m; exact z
  have pos (w : a.wait.isSome) : a.transcript.past ≠ [] := fun z => by have := (d₄ w).1; simp [Transcript.sid, z] at this
  have ov (m : (k.failed.lookup (x.rid, j)).isSome) : a.wait = none := by
    obtain ⟨-, ⟨q, m, z⟩, -⟩ := h.failed _ _ m; cases e₀.symm.trans m; exact z a ma
  have op' (m : (j, x.rid) ∈ s.γ.opened) : p.drawn.isSome ∨ a.wait = none := by
    obtain ⟨q, m, z⟩ := h.opened _ _ m; cases e₀.symm.trans m; exact z.imp_right fun z => z a ma
  refine (tc_reply z₀ fun b mb w => ?_).mono fun y s' _ ⟨u, gr, q⟩ => ⟨gr, fun load => ?_⟩
  · cases ma.symm.trans mb
    refine ⟨fun I m z => ?_, fun _ => nofun⟩
    rw [moved_sid (pos w), (d₄ w).1] at m; cases m; rw [← b₄]; exact z
  have dead {a'} (rs : s'.z.1.runs = s.z.1.runs.set p.no a') (tb : s'.z.1.tables = s.z.1.tables) (g : Same s.γ s'.γ) (w : a'.wait = none) (q : a'.party = a.party)
      (d : a'.transcript = a.transcript) (o : a'.own = a.own) := h.step (s' := s') (p' := { p with load := load }) (dealt := k.dealt)
    e e' u rs g.opened (.inl ⟨tb, g.tab⟩) (fun _ m => .inl (g.flow ▸ m)) rfl (fun _ _ _ => by rw [g.eat]) (fun _ _ u v m => ne u v (g.eat ▸ m)) (fun _ _ => rfl)
    ⟨q ▸ r'.seat, d ▸ r'.task, o ▸ r'.named, by simp [w], fun z => (fr z).elim, fun p m => by
      simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m; exact ⟨rfl, d₂, d₃, by simp [w]⟩⟩ (fun _ => .inr w) fun _ => ⟨w, g.eat⟩
  obtain ⟨⟨-, ⟨w, z⟩ | ⟨b, mb, w⟩⟩, g⟩ | ⟨b, κ, l, w, v, mb, hw, -, tb, dt, op, se⟩ := q
  · have : a.wait = none := (z a ma).elim id fun z => Option.eq_none_iff_forall_ne_some.2 fun κ m => (r'.shows κ m).2 z
    exact dead (a' := a) (by rw [w]; exact (set_same ma).symm) (by rw [w]) g this rfl rfl rfl
  · cases ma.symm.trans mb; exact dead (a' := { a with wait := none }) (by rw [w]) (by rw [w]) g rfl rfl rfl rfl
  cases ma.symm.trans mb
  have wt : a.wait.isSome := by simp [hw]
  obtain ⟨c₁, a', c₂, c₃, c₄, c₅, c₆, -⟩ := settled_wait se rfl ((r'.shows κ hw).1 ..)
  obtain ⟨rfl, -, tab, fl⟩ | ⟨z, -⟩ := tb _ ((moved_sid (pos wt)).trans (d₄ wt).1)
  swap; · have := (d₄ wt).2.1; rw [← b₄, z] at this; cases this
  have ea : s'.γ.eat = s.γ.eat := dt.elim (·.2) fun ⟨_, _, m, _⟩ => by cases m
  refine h.step (a' := a') e e' u c₂ op (.inl ⟨c₁, tab⟩) (fun _ m => .inl (fl ▸ m)) rfl (fun _ _ _ => by rw [ea]) (fun _ _ u v m => ne u v (ea ▸ m)) (fun _ _ => rfl)
    ⟨c₃.trans r'.seat, by rw [c₄]; exact r'.task, fun i m => ?_, c₆, fun z => (fr z).elim, fun q m => ?_⟩
    (fun m => (op' m).imp_right fun z => by rw [z] at wt; cases wt) fun m => by rw [ov m] at wt; cases wt
  · simp only [c₅, owned, if_neg (List.length_eq_zero_iff.not.2 (pos wt))]; exact r'.named i m
  · simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m
    refine ⟨rfl, d₂, d₃, fun _ => ⟨by rw [c₄]; exact (moved_sid (pos wt)).trans (d₄ wt).1, tab ▸ (d₄ wt).2.1, fun z => (nr z).elim, fun y m => ⟨?_, fun f₁ f₂ => (nr (d₂.2 ⟨f₁, f₂⟩)).elim⟩⟩⟩
    have := List.length_pos_iff.2 (pos wt); rw [c₄]; simp only [owned, Settle.moved, List.length_cons]; omega
theorem Inv.rebase (h : Inv k s) {rid j p p' a'} (e₀ : k.base.lookup (rid, j) = some p) (e₁ : p'.no = p.no) (e₂ : p'.rounds = p.rounds) (e₃ : p'.drawn = p.drawn)
    (u : s'.u = s.u) (g : s'.γ = s.γ) (tb : s'.z.1.tables = s.z.1.tables) (rs : s'.z.1.runs = s.z.1.runs.set p.no a')
    (ha : ∀ a ∈ s.z.1.runs[p.no]?, a' = a ∨ a' = { a with wait := none }) : Inv { k with base := ((rid, j), p') :: k.base } s' := by
  obtain ⟨t, root, e, e'⟩ := h.based _ _ _ e₀
  obtain ⟨-, -, -, -, -, a, ma, r⟩ := h.root _ _ _ _ _ e e'
  obtain ⟨-, d₂, d₃, d₄⟩ := r.base p e₀
  have ov (v : Over s p.no) : a'.wait = none := (ha a ma).elim (fun c => c ▸ v a ma) fun c => c ▸ rfl
  refine h.step (dealt := k.dealt) e e' u rs (by rw [g]) (.inl ⟨tb, by rw [g]⟩) (fun _ m => .inl (g ▸ m)) e₁ (fun _ _ _ => by rw [g]) (fun x salt f₁ f₂ m => ?_) (fun _ _ => rfl) ?_
    (fun m => ?_) fun m => ⟨?_, by rw [g]⟩
  · obtain ⟨q, m, z⟩ := h.eat x salt (g ▸ m); rw [f₁, f₂] at m; cases e₀.symm.trans m; exact e₃ ▸ e₂ ▸ z
  · have fr (z : k.dealt.lookup (rid, j) = none) : False := by rw [(r.fresh z).2] at e₀; cases e₀
    obtain rfl | rfl := ha a ma
    · refine ⟨r.seat, r.task, r.named, r.shows, fun z => (fr z).elim, fun q m => ?_⟩
      simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m
      rw [e₂, e₃, u, g]; exact ⟨e₁, d₂, d₃, d₄⟩
    · refine ⟨r.seat, r.task, r.named, nofun, fun z => (fr z).elim, fun q m => ?_⟩
      simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m
      rw [e₂, e₃]; exact ⟨e₁, d₂, d₃, nofun⟩
  · obtain ⟨q, m, z⟩ := h.opened _ _ m; cases e₀.symm.trans m; exact z.imp (e₃ ▸ id) ov
  · obtain ⟨-, ⟨q, m, z⟩, -⟩ := h.failed _ _ m; cases e₀.symm.trans m; exact ov z
theorem shut_iff {a b : Party G} : Shut (pairOf a b) ↔ a ∉ G.corrupt ∧ b ∉ G.corrupt := by
  unfold Shut pairOf
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; exact And.comm
theorem pair_cases {a b i j : Party G} (h : pairOf a b = pairOf i j) : a = i ∧ b = j ∨ a = j ∧ b = i := by
  simp only [pairOf, Prod.mk.injEq] at h
  rcases le_total a b with u | u <;> rcases le_total i j with v | v <;> simp_all
/-- What a disclosure of party j shows. -/
def Shown'' (s : St G) (rid : Dig) (j : Party G) (p : Base G) (keys : Party G → PairStreams × PairStreams) (d : ℕ → Pair) : Prop :=
  (∀ i ∉ G.corrupt, rid ∉ s.γ.flow ∧ ∃ τ, s.γ.tab rid = some τ ∧ keys i = (τ j i, τ i j)) ∧ ∀ x ∈ p.drawn, p.rounds → ¬ s.u.Free x.1 ∨ ∃ v, s.γ.eat x = some v ∧ d = nth v
theorem tc_abort (h : Inv k s) {rid j p} (e₀ : k.base.lookup (rid, j) = some p) : Tc (move (.abort p.no)) s fun y s' =>
    (s'.γ = s.γ ∧ Inv k s') ∧ Over s' p.no ∧ ∀ keys d, y = .disclosed keys d → Shown'' s' rid j p keys d := by
  obtain ⟨t, root, e, e'⟩ := h.based _ _ _ e₀
  obtain ⟨-, -, -, b₄, b₅, a, ma, r⟩ := h.root _ _ _ _ _ e e'
  obtain ⟨-, d₂, -, d₄⟩ := r.base p e₀
  refine (tc_move (fun _ _ _ e => by cases e) (ends_abort p.no s.z)).mono fun y s' _ ⟨q, u, g⟩ => ?_
  obtain ⟨n, -⟩ | ⟨b, mb, w, q⟩ := q
  · cases n.symm.trans ma
  cases ma.symm.trans mb
  dsimp only at w q
  refine ⟨⟨g, (h.rebase e₀ rfl rfl rfl u g (by rw [w]) (by rw [w]) fun b mb => by cases ma.symm.trans mb; exact .inr rfl).again e₀⟩, fun b mb => ?_, fun keys d z => ?_⟩
  · rw [w, Option.mem_def, List.getElem?_set_self (b₅ _ _ e')] at mb; cases mb; rfl
  obtain ⟨wt, at', rfl, rfl⟩ := q keys d z
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (d₄ wt).2.1
  rw [Shown'', g, u]
  refine ⟨fun i m => ⟨fun f => ?_, τ, hτ, ?_⟩, fun x m f => ((d₄ wt).2.2.2 x m).2 (d₂.1 f).1 (r.task ▸ at')⟩
  · obtain ⟨_, _, x, y⟩ := h.flow rid f; cases e.symm.trans x; exact at' (r.task ▸ y)
  simp only [World.own, (d₄ wt).1, Option.bind_some, b₄, hτ, r.named i m, if_neg m, r.seat, Option.getD_some, Option.getD_none]
/-- The values on the shelf grow, and nothing else changes. -/
def Filled (s s' : St G) : Prop := ∃ l l', s' = { s with u := { s.u with streams := l ++ s.u.streams, dithers := l' ++ s.u.dithers } }
theorem lookup_after {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a} (l' : List (A × B)) (h : (l.lookup a).isSome) : ((l' ++ l).lookup a).isSome := by
  induction l' with
  | nil => exact h
  | cons y l' ih => exact lookup_more y ih
theorem Filled.wider (h : Filled s s') : Wider s s' := by
  obtain ⟨l, l', rfl⟩ := h
  exact { Wider.refl (s := s) with streams := fun _ => lookup_after l, dithers := fun _ => lookup_after l' }
theorem Filled.trans {s'' : St G} (h : Filled s s') (h' : Filled s' s'') : Filled s s'' := by
  obtain ⟨l, l', rfl⟩ := h; obtain ⟨m, m', rfl⟩ := h'; exact ⟨m ++ l, m' ++ l', by simp⟩
theorem tr_fill {n : ℕ} {f : Fin n → Deeds G α} {P : Fin n → St G → Prop} (up : ∀ i s s', P i s → Filled s s' → P i s')
    (h : ∀ i s', Filled s s' → Tr (f i) s' fun _ s'' => Filled s' s'' ∧ P i s'') : Tr (each n f) s fun _ s' => Filled s s' ∧ ∀ i, P i s' := by
  induction n generalizing s with
  | zero => exact .ret ⟨⟨[], [], rfl⟩, nofun⟩
  | succ n ih =>
    exact (h 0 s ⟨[], [], rfl⟩).bind fun _ s₁ v => (ih (fun i => up i.succ) fun i s₂ w => h i.succ s₂ (v.1.trans w)).bind fun _ _ w =>
      .ret ⟨v.1.trans w.1, Fin.cases (up 0 _ _ v.2 w.1) w.2⟩
theorem tr_sets {rid j p keys d} (h : Shown'' s rid j p keys d) : Tr (each G.n fun i => do
      aid (.setStreams rid j i (keys i).1); aid (.setStreams rid i j (keys i).2)) s fun _ s' => Filled s s' ∧
      ∀ i, (s'.u.streams.lookup (rid, j, i)).isSome ∧ (s'.u.streams.lookup (rid, i, j)).isSome := by
  refine tr_fill (fun i _ _ u v => ⟨v.wider.streams _ u.1, v.wider.streams _ u.2⟩) fun i s' ⟨l, l', e⟩ => ?_
  subst e
  refine (tr_setStreams fun m => ?_).bind fun _ _ e => ?_
  · obtain ⟨n, τ, x, y⟩ := h.1 i (shut_iff.1 m).2; exact ⟨n, τ, x, by rw [y]⟩
  subst e
  refine (tr_setStreams fun m => ?_).mono fun _ _ e => ?_
  · obtain ⟨n, τ, x, y⟩ := h.1 i (shut_iff.1 m).1; exact ⟨n, τ, x, by rw [y]⟩
  subst e
  exact ⟨⟨[_, _], [], rfl⟩, lookup_more _ (by simp), by simp⟩
theorem tr_dithers {x : Sown G × Dig} {d : ℕ → Pair} (h : ¬ s.u.Free x.1 ∨ ∃ v, s.γ.eat x = some v ∧ d = nth v) :
    Tr (each 64 fun c => aid (.setDither x.1 x.2 c (d c))) s fun _ s' => Filled s s' ∧ ∀ c, (s'.u.dithers.lookup (x.1, x.2, c)).isSome := by
  refine tr_fill (fun i _ _ u v => v.wider.dithers _ u) fun c s' ⟨l, l', e⟩ => ?_
  subst e
  have h' : ¬ s.u.Free x.1 ∨ ∃ v, s.γ.eat (x.1, x.2) = some v ∧ v c = d c := h.imp id fun ⟨v, e, e'⟩ => ⟨v, e, by rw [e', nth, dif_pos c.2]⟩
  exact (tr_setDither (by exact h')).mono fun _ _ ⟨⟨l, e⟩, q⟩ => ⟨⟨[], l, e⟩, q⟩
theorem Inv.fail (h : Inv k s) {rid j p keys} (e₀ : k.base.lookup (rid, j) = some p) (ov : Over s p.no)
    (st : ∀ i, (s.u.streams.lookup (rid, j, i)).isSome ∧ (s.u.streams.lookup (rid, i, j)).isSome)
    (dt : ∀ x ∈ p.drawn, p.rounds → ∀ c, (s.u.dithers.lookup (x.1, x.2, c)).isSome) : Inv { k with failed := ((rid, j), keys) :: k.failed } s := by
  refine ⟨h.below, h.noroot, fun rid t root j c x x' => ?_, h.once, h.based, h.eat, h.opened, fun rid' j' m => ?_, h.flow⟩
  · obtain ⟨b₁, b₂, b₃, b₄, b₅, b, mb, r⟩ := h.root _ _ _ _ _ x x'
    exact ⟨b₁, b₂, b₃, b₄, b₅, b, mb, { r with }⟩
  obtain ⟨y, m⟩ := Option.isSome_iff_exists.1 m
  obtain ⟨e, -⟩ | ⟨-, m⟩ := lookup_new m
  swap; · exact h.failed _ _ (by simp [m])
  cases e
  refine ⟨st, ⟨p, e₀, ov⟩, fun c x salt m f₁ f₂ => ?_⟩
  obtain ⟨q, m, z⟩ := h.eat x salt m
  rw [f₁, f₂] at m; cases e₀.symm.trans m
  exact dt _ z.1 z.2 c
end MoulinMajority.Sealed.OnBytes.Chosen.Settle.Wider
