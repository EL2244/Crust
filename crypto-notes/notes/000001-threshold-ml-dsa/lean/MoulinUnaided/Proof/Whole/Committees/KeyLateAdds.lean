import MoulinUnaided.Proof.Whole.Channels.KeyLateAdds
import MoulinUnaided.Proof.Whole.Committees.KeyLateInv
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.After
open Classical Finset
variable {G : Setup} {T : Kinds} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {g : Ghost B.sight} {text seals : Bool}
  {u : Notes N T} {z z' : B.sight.St} {v : Vault N T} {F F' : Table N T} {A : Ora N T → Prop} {H : Bytes → Out} {K : Kem}
  {f : Prf G T} {sk : Host N → Bytes} {tab : Slot N → Bytes} {x : B.Q} {a : Aim G T} {β : Type}

theorem pairs_post {S : (y : Low B N) → Ground B N → M (y.Reply × Ground B N)} {R : Ground B N → Ground B N → Prop}
    (refl : ∀ s, R s s) (trans : ∀ s s' s'', R s s' → R s' s'' → R s s'') {P : Finset (Party G)} {d : β}
    {p : Party G → Party G → Lay B N β} {Q : Party G → Party G → β → Ground B N → Prop} (w : Ground B N)
    (hQ : ∀ a b y s s', Q a b y s → R s s' → Q a b y s')
    (hp : ∀ a b, a < b → a ∈ P \ G.C → b ∈ P \ G.C → ∀ s, R w s → Post H S (p a b) s fun y s' => R s s' ∧ Q a b y s') :
    Post H S (pairs P d p) w fun π s => R w s ∧ ∀ a b, a < b → a ∈ P \ G.C → b ∈ P \ G.C → Q a b (π a b) s := by
  refine Post.family refl trans (P := fun a (π : Party G → β) s => ∀ b, a < b → a ∈ P \ G.C → b ∈ P \ G.C → Q a b (π b) s) w
    (fun a π s s' h h' b h1 h2 h3 => hQ _ _ _ _ _ (h b h1 h2 h3) h') fun a s hs => ?_
  refine Post.family refl trans (P := fun b y s => a < b → a ∈ P \ G.C → b ∈ P \ G.C → Q a b y s) s
    (fun b y s s' h h' h1 h2 h3 => hQ _ _ _ _ _ (h h1 h2 h3) h') fun b s' hs' => ?_
  split_ifs with h
  · exact (hp a b h.1 h.2.1 h.2.2 s' (trans _ _ _ hs hs')).mono fun y s'' h' => ⟨h'.1, fun _ _ _ => h'.2⟩
  · exact .pure ⟨refl _, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
structure Tested (g : Ghost B.sight) (u : Notes N T) (z : B.sight.St) (v : Vault N T) (a : Aim G T) : Prop where
  late : a.step ≠ .start ∧ ∀ r l, a.step ≠ .first r l
  seat : a.seat ∈ crew a.task
  one : ∀ d y, a.step = .test (.inl .one) d y → g.rid z a.run ≠ none ∧ ∀ j t r, g.Is z a.run j t r → Partners g u z v j t r
  gate : ∀ d y, a.step = .test (.inl .final) d y → ∃ r, g.rid z a.run = some r ∧ ∀ b ∈ crew a.task, ∃ c, g.Is z c b a.task r ∧ g.met z c
variable {done : Done T}
theorem went_born (ht : Tested g u z v a) (hW : g.Went z (some a) done z') : g.born z' = g.born z := funext fun c =>
  (hW.born c).resolve_right fun h => by
    obtain ⟨b, hb, h', -⟩ := hW.started h.1
    cases hb; exact ht.late.1 h'
theorem went_rid (ht : Tested g u z v a) (hW : g.Went z (some a) done z') : g.rid z' = g.rid z := funext fun c =>
  (hW.rid c).resolve_right (by rintro ⟨b, hb, -, ⟨r, l, h⟩, -⟩; cases hb; exact ht.late.2 r l h)
theorem went_is (ht : Tested g u z v a) (hW : g.Went z (some a) done z') : g.Is z' = g.Is z := by
  funext c j t r; simp only [Ghost.Is, went_born ht hW, went_rid ht hW]
theorem went (h : Inv g text u z v F) (ht : Tested g u z v a) (hW : g.Went z (some a) done z') (hF : Ext A F F')
    (h1 : ∀ k r i j, ¬ A (.named k (.encryption r i j))) (h2 : ∀ k r, A (.named k (.pad r)) ∨ A (.named k (.share r)) → g.passed z' r)
    (h3 : ∀ k n d, A (.named k (.request n d)) → (g.stored z' n d).isSome)
    (hs : text → ∀ n d π, done = .wave n d → g.stored z n d = none → g.stored z' n d = some π → Holds g u z' v F' n d π) :
    Inv g text u z' v F' := by
  refine move h hW.toGrows (went_born ht hW) (went_rid ht hW) (fun c => (hW.met c).1) (fun c hc => ?_)
    (fun r => (hW.passed r).1) (fun r hr => ?_) (fun n d π hπ => ?_) (fun e n d π hπ => ?_) hF
    (fun k r i j h' => absurd h' (h1 k r i j)) h2 h3
  · refine ((hW.met c).2 hc).imp_right ?_
    rintro ⟨b, hb, rfl, d, y, e⟩; cases hb; exact ht.one d y e
  · refine ((hW.passed r).2 hr).imp_right ?_
    rintro ⟨⟨no, e⟩, b, hb, hr⟩
    obtain ⟨b', hb', ⟨d, y, e'⟩, -⟩ := hW.gated no e
    cases hb; cases hb'
    obtain ⟨r', hr', hc⟩ := ht.gate d y e'
    obtain rfl : r' = r := Option.some.inj (hr'.symm.trans hr)
    exact ⟨_, ⟨_, ht.seat⟩, fun b hb => (hc b hb).imp fun c h => h.1⟩
  · rcases hW.stored n d with e | ⟨-, e⟩
    · rw [e, hπ]
    · rw [e] at hπ; cases hπ
  · rcases hW.stored n d with e' | ⟨e', e''⟩
    · exact .inl (e' ▸ hπ)
    · exact .inr (hs e n d π e' e'' hπ)
theorem went_same (h : Inv g text u z v F) (ht : Tested g u z v a) (hW : g.Went z (some a) done z')
    (hs : text → ∀ n d, done ≠ .wave n d) : Inv g text u z' v F :=
  went (A := fun _ => False) h ht hW (.refl _ _) (fun _ _ _ _ => id) (fun _ _ h => h.elim False.elim False.elim)
    (fun _ _ _ => False.elim) fun e n d _ e' => absurd e' (hs e n d)
theorem refit_post (t n π r) (w : Ground B N) : Post H (server K f sk tab seals) (Coin.call (Low.refit x t n π r)) w fun _ w' =>
    ∀ done, w' = ((B.sight.fitted x t n π ((r, done), w.1)).2, w.2) := Post.call fun o ho => by
  obtain ⟨z, v, F⟩ := w
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
  exact fun _ => rfl
variable {e : Given G} {y : Dealt} {r : B.R x}
theorem adds_gated (hg : Lawful' H g) (h : Inv g text u z v F) (hA : g.Aims z x (some a)) (ht : Tested g u z v a) {no}
    (ho : ((r, .gated no), z') ∈ (B.goes B.below H x y z).support) (hW : g.Went z (some a) (.gated no) z') :
    Post H (server K f sk tab seals) (adds K text tab x a e u r (.gated no)) (z', v, F) fun o w => Safe g text o.2 w := by
  obtain ⟨b, hb, ⟨d, l, hs⟩, -⟩ := hW.gated no rfl
  cases hb
  obtain ⟨rid, hr, hc⟩ := ht.gate d l hs
  have crew' {z''} (hW : g.Went z (some a) (.gated no) z'') : ∀ b ∈ crew a.task, ∃ c, g.Is z'' c b a.task rid ∧ g.met z'' c :=
    fun b hb => (hc b hb).imp fun c h' => ⟨went_is ht hW ▸ h'.1, (hW.met c).1 h'.2⟩
  simp only [adds, h.rid, hr]
  split_ifs with hi
  swap
  · exact .pure (.inr (kept (went_same h ht hW (by simp [hi])) (crew' hW) no))
  let A : Ora N T → Prop := fun y => ∃ k, y = .named k (.pad rid) ∨ y = .named k (.share rid)
  refine (pairs_post (Q := fun _ _ _ _ => True) (Read.refl A) Read.trans _ (fun _ _ _ _ _ _ _ => trivial)
    fun a b _ _ _ s _ => ?_).bind fun π w hw => .map ((refit_post _ _ _ _ _).mono fun _ w' e => ?_)
  · exact (eval_post (A := A) s _ _ (by simp) fun k _ => ⟨k, .inl rfl⟩).bind fun _ s' h1 =>
      (eval_post (A := A) s' _ _ (by simp) fun k _ => ⟨k, .inr rfl⟩).bind fun _ _ h2 => .pure ⟨h1.1.trans _ _ _ h2.1, trivial⟩
  obtain ⟨z₁, v₁, F₁⟩ := w
  obtain ⟨⟨rfl, rfl, hF⟩, -⟩ := hw
  rw [e (.gated no)]
  have hm := fitted_mem hg h.good hA ho (n := none) rfl π
  refine (hg.go x y z _ h.good hA _ hm).imp_right fun hW' => (kept (went h ht hW' hF ?_ ?_ ?_ (by simp [Sight.fitted])) (crew' hW') no)
  · rintro k r i j ⟨_, e | e⟩ <;> cases e
  · obtain ⟨b, hb, -, hp⟩ := hW'.gated no rfl
    cases hb
    rintro k r (⟨_, e | e⟩ | ⟨_, e | e⟩) <;> cases e <;> exact (hp _ hr).2
  · rintro k n d ⟨_, e | e⟩ <;> cases e
theorem adds_wave (hg : Lawful' H g) (h : Inv g text u z v F) (hA : g.Aims z x (some a)) (ha : g.Aimed z a)
    (ht : Tested g u z v a) {n d} (ho : ((r, .wave n d), z') ∈ (B.goes B.below H x y z).support) (hl : ¬ g.lost z'.2)
    (hW : g.Went z (some a) (.wave n d) z') :
    Post H (server K f sk tab seals) (adds K text tab x a e u r (.wave n d)) (z', v, F) fun o w => Safe g text o.2 w := by
  obtain ⟨b, hb, -, rid, hr, hroot, hp⟩ := hW.wave n d rfl
  cases hb
  replace hr : g.rid z a.run = some rid := hr
  simp only [adds, h.rid, hr]
  split_ifs with hi
  swap
  · exact .pure (.inr (went_same h ht hW fun e => absurd e hi))
  have named (b c) (hbc : b < c) (hb : b ∈ a.task.old \ G.C) (hc : c ∈ a.task.old \ G.C) :
      ∃ k, v.key (u.key (.inl rid) b c) = .inr k := by
    obtain ⟨t, ⟨i, hi⟩, hcrew⟩ := h.passed rid hp
    have mem {i} (hi : i ∈ a.task.old \ G.C) : i ∈ crew a.task := mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hi).1, (mem_sdiff.1 hi).2⟩
    have hI : g.Is z a.run a.seat a.task rid := ⟨ha.born ht.late.1, hr⟩
    obtain ⟨c₀, h₀⟩ := hcrew i hi
    obtain rfl : t = a.task := (h.once _ _ _ _ _ _ _ h₀ hI).1
    obtain ⟨c₁, h₁⟩ := hcrew b (mem hb)
    exact (h.named _ _ _ _ h₁ c (mem_erase.2 ⟨hbc.ne', mem hc⟩)).imp fun k hk => hk.1
  let A : Ora N T → Prop := fun y => ∃ k, y = .named k (.request n d)
  refine (pairs_post (Q := fun b c π s => ∀ k, v.key (u.key (.inl rid) b c) = .inr k → s.2.2 (.named k (.request n d)) = some π)
    (Read.refl A) Read.trans _ (fun _ _ _ _ _ h1 h2 k hk => h2.2.2.1 _ _ (h1 k hk)) fun b c _ _ _ s hs => ?_).bind
    fun π w hw => .map ((refit_post _ _ _ _ _).mono fun _ w' e => ?_)
  · exact (eval_post (A := A) s _ _ (by simp) fun k _ => ⟨k, rfl⟩).mono fun _ s' h1 => ⟨h1.1, fun k hk => h1.2 k (hs.2.1 ▸ hk)⟩
  obtain ⟨z₁, v₁, F₁⟩ := w
  obtain ⟨⟨rfl, rfl, hF⟩, hπ⟩ := hw
  rw [e (.wave n d)]
  have hst := hg.stores x y z a h.good hA _ ho hl n d rfl π
  have none1 : ∀ k r i j, ¬ A (.named k (.encryption r i j)) := by rintro k r i j ⟨_, e⟩; cases e
  have none2 {p : T.Sid → Prop} : ∀ k r, A (.named k (.pad r)) ∨ A (.named k (.share r)) → p r := by
    rintro k r (⟨_, e⟩ | ⟨_, e⟩) <;> cases e
  cases hz : g.stored z n d with
  | none =>
    obtain ⟨π', hπ', hal⟩ := hst.1 hz
    have hm := fitted_mem hg h.good hA ho (n := some n) (by simp [Ghost.drew, hz]) π
    refine (hg.go x y z _ h.good hA _ hm).imp_right fun hW' => (went h ht hW' hF none1 none2 ?_ fun _ n' d' π'' e _ e' => ?_)
    · rintro k n d ⟨_, e⟩; cases e; rw [hπ']; rfl
    · cases e
      obtain rfl : π' = π'' := Option.some.inj (Eq.trans (Eq.symm hπ') e')
      obtain ⟨b, hb, -, rid', hr', hroot', -⟩ := hW'.wave n d rfl
      cases hb
      obtain rfl : rid = rid' := Option.some.inj (hr.symm.trans hr')
      exact ⟨_, _, hroot', (hW'.passed _).1 hp, fun b c h1 h2 h3 => (named b c h1 h2 h3).imp fun k hk => ⟨hk, hal b c h1 h2 h3 ▸ hπ b c h1 h2 h3 k hk⟩⟩
  | some π₀ =>
    obtain ⟨t, r', h1, -, h2⟩ := h.stored hi n d π₀ hz
    obtain ⟨rfl, rfl⟩ : t = a.task ∧ r' = rid := by simpa using (hW.root _ _ h1).symm.trans hroot
    rw [hst.2 π₀ hz fun b c h3 h4 h5 => by
      obtain ⟨k, hk, hv⟩ := h2 b c h3 h4 h5
      exact Option.some.inj ((hπ b c h3 h4 h5 k hk).symm.trans (hF.1 _ _ hv))]
    refine .inr (went h ht hW hF none1 none2 ?_ fun _ n' d' _ e e' => ?_)
    · rintro k n d ⟨_, e⟩; cases e
      rcases hW.stored n d with e | ⟨-, e⟩
      · rw [e, hz]; rfl
      · rw [e] at hz; cases hz
    · cases e; rw [hz] at e'; cases e'
theorem goes_post (hE : KeepsEcho) (hg : Lawful' H g) (h : Inv g text u z v F) (hA : g.Aims z x (some a)) (ha : g.Aimed z a)
    (ht : Tested g u z v a) : Post H (server K f sk tab seals)
      (do let (r, done) ← Coin.call (Low.go x y); adds K text tab x a e u r done) (z, v, F) fun o w => Safe g text o.2 w := by
  refine (go_post x y _).bind fun ⟨r, done⟩ ⟨z', w⟩ ⟨ho, hw⟩ => ?_
  obtain rfl : w = (v, F) := hw
  by_cases hl : g.lost z'.2
  · exact (lost_post hg _ _ hl).mono fun _ _ => .inl
  have hW := (hg.go x y z _ h.good hA _ ho).resolve_left hl
  cases done with
  | nothing =>
    refine Post.mono (P := fun o w => o.2 = u ∧ w = (z', v, F)) ?_ ?_
    · unfold adds; cases u.rid a.run <;> exact .pure ⟨rfl, rfl⟩
    · rintro o w ⟨e, rfl⟩; exact .inr (e ▸ went_same h ht hW (by simp))
  | started =>
    obtain ⟨b, hb, h', -⟩ := hW.started rfl
    cases hb; exact absurd h' ht.late.1
  | echo n d l =>
    obtain ⟨b, hb, -, rid, hr, h1, h2, -, h3⟩ := hW.echo n d l rfl
    cases hb
    exact hE G T N B g H K 0 f sk sk tab hg text seals x a e u (z', v, F) r n d l rid (went_same h ht hW (by simp))
      ⟨went_born ht hW ▸ ha.born ht.late.1, hr⟩ h1 h2 h3
  | gated no => exact adds_gated hg h hA ht ho hW
  | wave n d => exact adds_wave hg h hA ha ht ho hl hW
end MoulinUnaided.Whole.Pairwise.OnHosts.After
