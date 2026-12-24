import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvOrigin
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type} {g : (z : Ora T ⊕ Cell G) → Below T z} {S S' F : Kept T} {p : Description G}
def True' (g : (z : Ora T ⊕ Cell G) → Below T z) (L : Seen (Below T)) : Prop := ∀ a ∈ L, a.2 = g a.1
theorem True'.add {L} (h : True' g L) (l) : True' g (logOf g l ++ L) := fun a m => (List.mem_append.1 m).elim
  (fun m => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; rfl) (h a)
theorem logged_support {P : α → Prop} {q : Low T α} (h : Leaves P q) {l} (t : True' g l) :
    ∀ y ∈ (fixed g (q.serve (logger watch) l)).support, P y.1 ∧ l ⊆ y.2 ∧ True' g y.2 := by
  induction q generalizing l with
  | ret a => intro y hy; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy; exact ⟨h, fun _ x => x, t⟩
  | draw q k ih => intro y hy; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy; exact ih b (h b) t y hb
  | ask z k ih =>
    intro y hy
    have := ih (g z) (h _) (l := if watch z then ⟨z, g z⟩ :: l else l) (by
      split_ifs; exact fun a m => (List.mem_cons.1 m).elim (fun e => e ▸ rfl) (t a); exact t) y hy
    refine ⟨this.1, fun a m => this.2.1 ?_, this.2.2⟩
    split_ifs; exact List.mem_cons_of_mem _ m; exact m
theorem Ext.refl (S : Kept T) : Ext S S := ⟨fun _ x => x, fun _ x => x, fun _ x => x, id, fun _ q e => ⟨q, e, rfl, rfl, rfl, rfl, List.prefix_rfl, fun n => ⟨rfl, n⟩⟩⟩
theorem Ext.trans (h : Ext S S') (h' : Ext S' F) : Ext S F where
  log := List.Subset.trans h.log h'.log
  params p hp := h'.params p (h.params p hp)
  away := List.Subset.trans h.away h'.away
  forged a := h'.forged (h.forged a)
  past m q hq := by
    obtain ⟨q', a, b, c, d, e, f, k⟩ := h.past m q hq
    obtain ⟨q'', a', b', c', d', e', f', k'⟩ := h'.past m q' a
    exact ⟨q'', a', b'.trans b, c'.trans c, d'.trans d, e'.trans e, f.trans f', fun n => ⟨((k' (k n).2).1).trans (k n).1, (k' (k n).2).2⟩⟩
theorem Ext.same (l : S.2 ⊆ S'.2) (hp : ∀ p ∈ S.1.1.description, S'.1.1.description = some p) (a : S.1.1.away ⊆ S'.1.1.away)
    (f : S.1.2.forged.isSome → S'.1.2.forged.isSome) (e : S'.1.2.past = S.1.2.past) (e' : S'.1.1.runs = S.1.1.runs) : Ext S S' :=
  ⟨l, hp, a, f, fun _ q x => ⟨q, e ▸ x, rfl, rfl, rfl, rfl, List.prefix_rfl, fun n => ⟨rfl, e' ▸ n⟩⟩⟩
theorem Noted.mono {i} {q : Y T α} (h : Noted g S i q) (l : S.2 ⊆ S'.2) : Noted g S' i q := fun z a b => l (h z a b)
theorem Chain.mono {i a l now} (h : Chain g S p i a l now) (s : S.2 ⊆ S'.2) : Chain g S' p i a l now := by
  induction l generalizing a with
  | nil => exact h
  | cons x l ih => obtain ⟨a, b, c, d, e, f⟩ := h; exact ⟨a, b.mono s, c, d, e, ih f⟩
theorem Chain.kill {i a l now} (h : Chain g S p i a l now) : Chain g S p i a l none := by
  induction l generalizing a with
  | nil => exact .inl rfl
  | cons x l ih => obtain ⟨a, b, c, d, e, f⟩ := h; exact ⟨a, b, c, d, e, ih f⟩
theorem Chain.snoc {i a l b} {x : Repair.Run G × Reply G × Message G × Dig} (h : Chain g S p i a l (some x.1)) (n : Noted g S i (plan p i x.1 x.2.1))
    (d : (Hop.eval (reads g i) (plan p i x.1 x.2.1).run).map (·.2) = some x.2.2.2)
    (e : Hop.eval (reads g i) (x.1.step p 0 i x.2.1).run = some (x.2.2.1, b)) : Chain g S p i a (l ++ [x]) b := by
  induction l generalizing a with
  | nil => exact ⟨(h.resolve_left nofun).symm, n, d, b, e, .inr rfl⟩
  | cons y l ih => obtain ⟨a, b, c, d, e, f⟩ := h; exact ⟨a, b, c, d, e, ih f⟩
theorem Origin.mono {i y} (h : Origin g S i y) (e : Ext S S') (v : S'.1.1.vk = S.1.1.vk) : Origin g S' i y := by
  rcases h with ⟨q, hq, rfl, σ, rs, x, e', m, s, d, t, p, hp, k⟩ | ⟨m, q, hm, rfl, gid, V, P, b, t, k⟩ | ⟨w, f, n, k⟩
  · obtain ⟨m', hm⟩ := List.getElem?_of_mem hq
    obtain ⟨q', a, b, -, -, -, c, -⟩ := e.past m' q hm
    exact .inl ⟨q', List.mem_of_getElem? a, b, σ, rs, x, e', m, s, d, c.subset t, p, e.params p hp, k⟩
  · obtain ⟨q', a, b, -⟩ := e.past m q hm
    exact .inr (.inl ⟨m, q', a, b, gid, V, P, _, e.sealed t, k⟩)
  · exact .inr (.inr ⟨w, fun z hz => ⟨(f z hz).1.mono e.log, fun p a => e.away ((f z hz).2 p a)⟩, v ▸ n.mono e.log, v ▸ k⟩)
def Born (g : (z : Ora T ⊕ Cell G) → Below T z) (S : Kept T) (q : Past G) (now : Option (Repair.Run G)) : Prop :=
  Honest q.i ∧ ∃ p ∈ S.1.1.description, Logged g S (.inl (.h (.description p))) ∧
    (∃ r, q.sigma = g (.inr (.seed q.i (.run (at' g (.description p)) r)))) ∧ q.rs = at' g (.draw q.sigma (at' g (.description p)) .role) ∧
    q.one.nonce = at' g (.draw q.sigma (at' g (.description p)) .nonce) ∧
    q.one.coin = at' g (.coin (at' g (.description p)) q.i (at' g (.dealDraw q.rs .coin))) ∧
    q.one.deals = ((above q.i).map fun j => at' g (.dealDigest (at' g (.description p)) q.i j ((sent q.i j).map fun C => at' g (.dealDraw q.rs (.seed C))))) ∧
    Chain g S p q.i (some (.one q.sigma q.rs q.one)) q.steps now
theorem Born.mono {q now} (h : Born g S q now) (e : Ext S S') : Born g S' q now := by
  obtain ⟨a, p, hp, b, c, d, f, k, m, n⟩ := h
  exact ⟨a, p, e.params p hp, e.log b, c, d, f, k, m, n.mono e.log⟩
theorem Inv.frame (h : Inv g S) (e : Ext S S') (t : True' g S'.2) (z : S'.1.1.seed = S.1.1.seed) (v : S'.1.1.vk = S.1.1.vk)
    (hp : ∀ p ∈ S'.1.1.description, p ∉ S'.1.1.away ∧ ∀ i, Honest i → S.1.1.vk i = some (p.keys i)) (a : S'.1.2.past = S.1.2.past)
    (b : S'.1.1.runs = S.1.1.runs) (s : S.1.2.signed ⊆ S'.1.2.signed) (s' : ∀ y ∈ S'.1.2.signed, y ∈ S.1.2.signed ∨ Origin g S' y.1 y.2) :
    Inv g S' :=
  ⟨t, z.trans h.seed, v ▸ h.vk, v ▸ hp, a ▸ b ▸ h.seats, b ▸ h.caps, fun m q x => b ▸ Born.mono (h.past m q (a ▸ x)) e,
    fun y x => (s' y x).elim (fun x => (h.signed y x).mono e v) id, fun q x _ _ _ _ _ _ _ _ k j c d => s (h.heard q (a ▸ x) _ _ _ _ _ _ _ _ k j c d)⟩
theorem Inv.quiet (h : Inv g S) {s : State T} {f L} (l : S.2 ⊆ L) (t : True' g L) (hf : S.1.2.forged.isSome → f.isSome)
    (e : (s.seed, s.vk, s.description, s.away, s.runs) = (S.1.1.seed, S.1.1.vk, S.1.1.description, S.1.1.away, S.1.1.runs)) :
    Inv g ((s, { S.1.2 with forged := f }), L) ∧ Ext S ((s, { S.1.2 with forged := f }), L) := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨a, b, c, d, e⟩ := e
  have x : Ext S ((s, { S.1.2 with forged := f }), L) := .same l (fun p hp => c.trans hp) (by rewrite [d]; exact fun _ x => x) hf rfl e
  exact ⟨h.frame x t a b (by rw [c, d]; exact h.params) rfl e (fun _ x => x) fun _ => .inl, x⟩
theorem job_text {vk} {i : Party G} (hi : Honest i) (v : vk = some (G.W.identity.gen (g (.inr (.seed i .host)))).1) (j : Job G.W.identity β) :
    (jobOf g vk i (some j)).1 = Hop.eval (reads g i) (j.text (T := T)).run := by
  subst v
  cases j with
  | done b => rfl
  | sign c m rnd k => rw [eval_job]; simp only [jobOf, if_pos hi, Option.mem_def, Option.some.injEq, exists_eq_left', Bool.decide_eq_true]; rfl
theorem job_signed {C' ld w} (f : Fit T C' ld w) {vk} {i : Party G} (hi : Honest i) (v : vk = some (G.W.identity.gen (g (.inr (.seed i .host)))).1)
    {j : Option (Job G.W.identity β)} {y} (m : y ∈ (jobOf g vk i j).2) :
    ∃ c d rnd k s, j = some (.sign c d rnd k) ∧ y = (i, context c, d.bytes) ∧ (jobOf g vk i j).1 = some (k s) := by
  subst v
  rcases j with _ | _ | ⟨c, d, rnd, k⟩ <;> try cases m
  simp only [jobOf, if_pos hi] at m ⊢
  cases e : G.W.identity.sign (G.W.identity.gen (g (.inr (.seed i .host)))).2 (context c) d.bytes rnd with
  | none => rw [e] at m; cases m
  | some s => rw [e] at m; exact ⟨c, d, rnd, k, s, rfl, by simpa using m, by simp [Option.filter, f.sound _ _ _ _ _ e]⟩
end Rime.Estimates.Repair.Still.Keygen.Shell
