import Gyre.Records.Proof.ScrubNear
/-! # A tag that was not made is a fresh value -/
noncomputable section
namespace Gyre.Records.Shape
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header Coins)
open Gyre.Reshare (Committee dealt slice pick)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type} {enc : Text p π → Bytes} {S : Party p × Bytes → Prop} {z : Seeds p.N π}
  {keys : ℕ → Party p → Key} {ω : Coins p} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Stage} {m : Mem p π}

/-- The calls of a dealing: no tag, no gift, and only the dealer's own streams and header. -/
def Dealing (sid : Batch p π) (j : Party p) (reads : Prop) : Service p.N π ⊕ In p π → Prop
  | .inl (.sign i a) => reads ∧ i = j ∧ ∃ h, a = enc (.head sid h)
  | .inr (.tag ..) | .inr (.give ..) => False
  | .inr (.stream _ a i _) => reads ∧ a = sid ∧ i = j
  | _ => True
/-- The check of a list verifies signatures and fetches links, and what passes is a list of members of the right size. -/
theorem path_checkList {ok : Service p.N π ⊕ In p π → Prop} (h₁ : ∀ i m s, ok (.inl (.verify i m s))) (h₂ : ∀ t b, ok (.inl (.link t b)))
    (h₃ : ∀ a ek, ok (.inl (.wrap a ek))) (σ : Drawn p π) (n x M e a b coins) : Path ok (Ans S)
    (fun r => r.isSome → x.members = none ∧ M x.party = some n ∧ (∀ i, (M i).isSome → i ∈ x.job.com.members) ∧
      x.job.com.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ x.job.com.T + x.job.com.f) (checkList enc σ n x M e a b coins) := by
  unfold checkList
  refine (Path.each' fun i => ?_).bind fun _ _ => (Path.each' fun i => ?_).bind fun _ _ => (Path.each' fun i => ?_).bind fun _ _ => ?_
  · cases M i with
    | none => trivial
    | some k => exact (path_signedBy h₁ ..).imp fun _ _ => trivial
  · exact (path_signedBy h₁ ..).imp fun _ _ => trivial
  · split
    · trivial
    · split
      · exact path_linkTo h₂ h₃ ..
      · trivial
  · rw [Path.pure_iff]; split
    · next h => exact fun _ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    · intro h; cases h
theorem path_admit (σ : Drawn p π) (n x M e a b coins sid j) : Path (Dealing (enc := enc) sid j False) (Ans S)
    (fun r => r.isSome → x.members = none ∧ M x.party = some n) (checkList enc σ n x M e a b coins) :=
  (path_checkList (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) ..).imp fun _ h r => ⟨(h r).1, (h r).2.1⟩
theorem path_publish {ok : Service p.N π ⊕ In p π → Prop} (x : Proc p π) (M e links k coins mine κ item sigma)
    (h1 : ∀ b K ct a i l κ, ok (.inr (.mask b K ct a i l κ))) (h2 : ∀ a i w, ok (.inr (.deal a i w)))
    (h3 : ∀ h, ok (.inl (.sign x.party (enc (.head (x.job, M) h))))) :
    Path ok (Ans S) (fun r => ∃ h, r.2 = { x with members := some (M, e), out := k, coins, own := some h, mine })
      (publish enc x M e links k coins mine κ item (fun w => ask (.deal (x.job, M) x.party w)) sigma) := by
  unfold publish
  refine (Path.each' fun l => ?_).bind fun _ _ => (path_ask (h2 ..)).bind fun _ _ => (path_use (h3 _)).bind fun _ _ => ⟨_, rfl⟩
  cases links l with
  | none => trivial
  | some c => exact (path_masked h1 ..).map fun _ _ => trivial
variable (enc keys) in
/-- The dealing after its reads of streams. -/
def closing (n : ℕ) (x : Proc p π) (M : Members p) (e : Party p → π.kem.EK)
    (links : Party p → Option (Bool × π.kem.CT × Key)) (coins : Party p → Key) (κ : Party p → Digest) (s : Party p → Rows p Fq) :
    Code p π (Sent p π × Proc p π) :=
  let c : Rows p (Poly p) := fun t => through x.job.com M x.party (s · t)
  publish enc x M e links (keys n) coins (fun t => x.job.com.at (c t) x.party) κ (fun l t => x.job.com.at (c t) l - s l t) (fun w => ask (.deal (x.job, M) x.party w))
    fun γ => (header (Batch.rows (x.job, M)) c γ).sigma
variable (enc keys) in
def body (n : ℕ) (x : Proc p π) (M : Members p) (e : Party p → π.kem.EK)
    (links : Party p → Option (Bool × π.kem.CT × Key)) (coins : Party p → Key) : Code p π (Sent p π × Proc p π) :=
  (each p.N fun l => ask (.kappa (keys n l) (x.job, M) x.party l)) >>= fun κ =>
  (each p.N fun l => spread (Batch.rows (x.job, M)) <$> ask (.stream (keys n l) (x.job, M) x.party l)) >>= fun s =>
  closing enc keys n x M e links coins κ s
def streamsOf (c : Rows p (Poly p)) (sid : Batch p π) (j : Party p) (u : Party p → Rows p Fq) (l : Party p) : Rows p Fq :=
  fun t => sid.1.com.at (trim sid.rows c t) l - gaps sid j u l t
theorem dealAt_eq (n x M e a b) : dealAt g z keys ω enc n x M e a b m = sample (unif _) >>= fun coins =>
    inside g z keys m (checkList enc m.state.seeds n x M e a b coins) >>= fun r =>
    r.1.elim (pure ({}, { m with book := r.2 })) fun links => sample (unif _) >>= fun u =>
      let m' : Mem p π := { m with book := r.2, streams := update m.streams n (streamsOf (dealt ω x.job.com n) (x.job, M) x.party u) }
      (fun y => (y.1.1, { m' with book := y.2, state := { m.state with procs := m.state.procs.set n y.1.2 } })) <$>
        inside g z keys m' (body enc keys n x M e links coins) := by
  unfold dealAt
  refine congrArg (Prog.bind _) (funext fun coins => congrArg (Prog.bind _) (funext fun ⟨links, book⟩ => ?_))
  cases links with
  | none => rfl
  | some links => simp only [pure_bind, Option.elim, ← bind_pure_comp]; rfl
theorem path_closing {ok : Service p.N π ⊕ In p π → Prop} (n) (x : Proc p π) (M e links coins κ s)
    (h1 : ∀ b K ct a i l κ, ok (.inr (.mask b K ct a i l κ))) (h2 : ∀ a i w, ok (.inr (.deal a i w)))
    (h3 : ∀ h, ok (.inl (.sign x.party (enc (.head (x.job, M) h))))) :
    Path ok (Ans S) (fun r => ∃ h f, r.2 = { x with members := some (M, e), out := keys n, coins, own := some h, mine := f })
      (closing enc keys n x M e links coins κ s) := (path_publish x M e links _ _ _ _ _ _ h1 h2 h3).imp fun _ ⟨h, e⟩ => ⟨h, _, e⟩
theorem path_body (n) (x : Proc p π) (M e links coins) : Path (Dealing (enc := enc) (x.job, M) x.party True) (Ans S)
    (fun r => ∃ h f, r.2 = { x with members := some (M, e), out := keys n, coins, own := some h, mine := f })
      (body enc keys n x M e links coins) := by
  unfold body
  refine Path.bind (mid := fun _ => True) (Path.each' fun l => ?_) fun _ _ =>
    Path.bind (mid := fun _ => True) (Path.each' fun l => ?_) fun _ _ => ?_
  · exact path_ask (y := .kappa (keys n l) (x.job, M) x.party l) trivial
  · exact (path_ask (y := .stream (keys n l) (x.job, M) x.party l) ⟨trivial, rfl, rfl⟩).map fun _ _ => trivial
  · exact path_closing n x M e links coins _ _ (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ => trivial) fun h => ⟨trivial, rfl, h, rfl⟩
theorem dealt_moves {s : State p π} {n : ℕ} {x : Proc p π} {M e h f coins} (fi : Fine keys s) (hx : s.procs[n]? = some x)
    (h0 : x.members = none) (hM : M x.party = some n) :
    let s' : State p π := { s with procs := s.procs.set n { x with members := some (M, e), out := keys n, coins, own := some h, mine := f } }
    Grows s s' ∧ Fine keys s' := by
  have k : Keeps x { x with members := some (M, e), out := keys n, coins, own := some h, mine := f } :=
    ⟨rfl, rfl, by simp [h0], fun _ h => h, fun h => ⟨h, rfl⟩⟩
  exact ⟨grows_set hx k rfl, fine_set fi hx k ⟨fun _ e => by cases e; exact ⟨hM, rfl⟩, (fi n x hx).2.2.2⟩ rfl rfl fun _ => .inl⟩

/-- The private table may hold a tag only if its sender is corrupt, its receiver has disclosed, or it was made. -/
def Permit (m : Mem p π) (a : In p π ⊕ In p π) : Prop := ∀ k sid i l y, a = .inr (.tag k sid i l y) →
  l ∈ p.C ∨ (∃ n, sid.2 i = some n ∧ n ∈ m.opened) ∨ ∃ w, m.state.dealer sid l = some w ∧ y ∈ w.2.said ∧ (w.2.keys i).isSome
theorem Permit.mono {m m' : Mem p π} {a} (h : Permit m a) (f : Fine keys m.state) (gr : Grows m.state m'.state)
    (o : ∀ n ∈ m.opened, n ∈ m'.opened) : Permit m' a := fun k sid i l y e =>
  (h k sid i l y e).imp id <| Or.imp (fun ⟨n, h1, h2⟩ => ⟨n, h1, o n h2⟩) fun ⟨w, h1, h2, h3⟩ => by
    obtain ⟨y, hy, kp⟩ := gr.dealer h1
    exact ⟨_, hy, kp.said _ h2, by rw [(kp.settled ((f _ _ (dealer_iff.1 h1).2.1).2.2.2 i h3)).2]; exact h3⟩
theorem path_look (hg : g ≠ 0) (honest : Prop) (x : In p π) : Path (fun a => ∀ k sid i l y, a = .inr (.tag k sid i l y) →
    (∃ k', x = .tag k' sid i l y) ∧ (honest ∨ m.Shown sid i l)) (fun _ _ => True) (fun _ => True) (look g z keys honest m x) := by
  have no {β : Type} (c : In p π ⊕ In p π) (hc : ∀ k sid i l y, c ≠ .inr (.tag k sid i l y)) (f : _ → Tabs p π β)
      (hf : ∀ r, Path (fun a => ∀ k sid i l y, a = .inr (.tag k sid i l y) → (∃ k', x = .tag k' sid i l y) ∧ (honest ∨ m.Shown sid i l))
        (fun _ _ => True) (fun _ => True) (f r)) :
      Path (fun a => ∀ k sid i l y, a = .inr (.tag k sid i l y) → (∃ k', x = .tag k' sid i l y) ∧ (honest ∨ m.Shown sid i l))
        (fun _ _ => True) (fun _ => True) (Prog.ask c f) := ⟨fun k sid i l y e => (hc k sid i l y e).elim, fun r _ => hf r⟩
  have one (c : In p π ⊕ In p π) (hc : ∀ k sid i l y, c ≠ .inr (.tag k sid i l y)) :
      Path (fun a => ∀ k sid i l y, a = .inr (.tag k sid i l y) → (∃ k', x = .tag k' sid i l y) ∧ (honest ∨ m.Shown sid i l))
        (fun _ _ => True) (fun _ => True) (call c : Tabs p π _) := no c hc _ fun _ => trivial
  cases x with
  | tag k sid i l y =>
    unfold look; dsimp only
    cases drawn keys sid i l with
    | none => exact one _ (by simp)
    | some a =>
      dsimp only; split
      · rename_i h
        refine no _ (by simp) _ fun r => ?_
        show Path _ _ _ (ite _ _ _); split
        · exact ⟨fun k' sid' i' l' y' e => by cases e; exact ⟨⟨_, rfl⟩, h.imp id fun h => h.resolve_left hg⟩, fun _ _ => trivial⟩
        · exact one _ (by simp)
      · exact one _ (by simp)
  | pad k sid V G v i l =>
    unfold look; dsimp only
    split
    · exact one _ (by simp)
    split
    · split
      · exact no _ (by simp) _ fun _ => no _ (by simp) _ fun _ => by show Path _ _ _ (ite _ _ _); split <;> exact one _ (by simp)
      · exact one _ (by simp)
    · exact one _ (by simp)
  | stream k sid i l =>
    unfold look; dsimp only; split
    · exact (one _ (by simp)).map fun _ _ => trivial
    · exact one _ (by simp)
  | give K ct sid V i j =>
    unfold look; dsimp only; split
    · exact (one _ (by simp)).map fun _ _ => trivial
    · exact one _ (by simp)
  | deal => unfold look; exact one _ (by simp)
  | coin => unfold look; exact one _ (by simp)
  | _ => unfold look; dsimp only; split <;> exact one _ (by simp)
/-- Honest code fills the private table at the tags that it reads, and at no other. -/
theorem inside_tags (hg : g ≠ 0) {ok post} {c : Code p π α} (hc : Path ok (Ans fun _ => True) post c) {P : In p π ⊕ In p π → Prop}
    (hP : ∀ a, (∀ k sid i l y, a = .inr (.tag k sid i l y) → ∃ k', ok (.inr (.tag k' sid i l y))) → P a) {T : Tables p π}
    (hT : ∀ a, T a ≠ none → P a) : ∀ r ∈ (runs (inside g z keys m c) T).support, post r.1.1 ∧ ∀ a, r.2 a ≠ none → P a :=
  fun r hr => (inside_holds (I := fun T => ∀ a, T a ≠ none → P a) hc (fun _ _ _ => trivial) (fun _ _ => trivial)
    (fun x U hx hU r hr => (fills ((path_look hg True x).mono (fun a ha => hP a fun k sid i l y e => let ⟨⟨k', e'⟩, _⟩ := ha k sid i l y e; ⟨k', e' ▸ hx⟩)
      fun _ => id) (fun _ _ => trivial) hU r hr).2) hT r hr).imp id And.right

def Clean (keys : ℕ → Party p → Key) (m : Mem p π) (T : Tables p π) : Prop := Fine keys m.state ∧ ∀ a, T a ≠ none → Permit m a
variable (Γ H E) in
/-- The memory in which a move runs. -/
abbrev noting (m : Mem p π) (mv : Move p π) : Mem p π := { m with gifts := noted Γ H E m.state m.gifts mv }
theorem host_cases (mv : Move p π) (m : Mem p π) :
    (∃ n M e a b x, mv = .deal n M e a b ∧ m.state.procs[n]? = some x ∧ ∀ g ω,
      host g z keys ω enc Γ H E (.inr mv) m = dealAt g z keys ω enc n x M e a b m) ∨
    (∀ n M e a b, mv = .deal n M e a b → m.state.procs[n]? = none) ∧ ∀ g ω, host g z keys ω enc Γ H E (.inr mv) m =
      (fun y => (y.1.1, { noting Γ H E m mv with
        state := y.1.2, book := y.2
        opened := if mv matches .disclose .. ∧ y.1.1.keys ≠ [] then mv.proc :: m.opened else m.opened })) <$>
      inside g z keys (noting Γ H E m mv) (drive enc Γ H E (strict g m mv) m.state) := by
  by_cases h : ∃ n M e a b x, mv = .deal n M e a b ∧ m.state.procs[n]? = some x
  · obtain ⟨n, M, e, a, b, x, rfl, hx⟩ := h
    exact .inl ⟨n, M, e, a, b, x, rfl, hx, fun g ω => by simp only [host, Move.proc, hx]⟩
  · refine .inr ⟨fun n M e a b e' => ?_, fun g ω => ?_⟩
    · by_contra h'; obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h'
      exact h ⟨n, M, e, a, b, x, e', hx⟩
    · unfold host; dsimp only; split
      · next hx => exact (h ⟨_, _, _, _, _, _, rfl, hx⟩).elim
      · rfl
theorem sieve_proc (s : State p π) (mv : Move p π) : (sieve s mv).proc = mv.proc := by
  unfold sieve; repeat' split
  all_goals rfl
theorem sieve_deal {s : State p π} {mv : Move p π} {n M e a b} (h : sieve s mv = .deal n M e a b) : mv = .deal n M e a b := by
  unfold sieve at h; repeat' split at h
  all_goals first | exact h | cases h
theorem tested_sieve {s : State p π} {mv : Move p π} {x M l y} (hx : s.procs[mv.proc]? = some x) (hM : x.members = some M)
    (h : Tested x (sieve s mv) l y) :
    l ∈ p.C ∨ ∃ w, s.dealer (x.job, M.1) l = some w ∧ y ∈ w.2.said ∧ (w.2.keys x.party).isSome := by
  have key (y : Party p → Claim p π) (τ a) (e : scrub s x (x.job, M.1) y τ l = some (.inl a)) :
      l ∈ p.C ∨ ∃ w, s.dealer (x.job, M.1) l = some w ∧ y l ∈ w.2.said ∧ (w.2.keys x.party).isSome := by
    unfold scrub at e; split at e
    · split at e
      · assumption
      · cases e
    · next h => exact (h _ e).elim
  unfold sieve at h; rw [hx] at h; dsimp only at h; rw [hM] at h
  cases hV : x.script <;> rw [hV] at h <;> cases mv <;> simp only [Tested, hV, Option.mem_def, reduceCtorEq, false_and,
    exists_false, and_false, Option.some.injEq, exists_eq_left'] at h
  all_goals obtain ⟨⟨a, e⟩, rfl⟩ := h; exact key _ _ a e
theorem clean_step (x : In p π ⊕ Move p π) {T : Tables p π} (h : Clean keys m T) :
    ∀ r ∈ (runs (host 2 z keys ω enc Γ H E x m) T).support, Clean keys r.1.2 r.2 := by
  intro r hr
  cases x with
  | inl x =>
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    refine ⟨h.1, (fills ((path_look (by decide) False x).mono (fun a ha k sid i l y e => ?_) fun _ => id)
      (fun _ _ => trivial) h.2 y hy).2⟩
    obtain ⟨w, h1, h2⟩ := (ha k sid i l y e).2.resolve_left id
    exact h2.imp (fun h => (mem_inter.1 h).1) fun h2 => .inl ⟨_, (dealer_iff.1 h1).1, h2⟩
  | inr mv =>
    rcases host_cases (z := z) (keys := keys) (enc := enc) (Γ := Γ) (H := H) (E := E) mv m with ⟨n, M, e, a, b, x, rfl, hx, eq⟩ | ⟨hm, eq⟩
    · rw [eq, dealAt_eq] at hr
      obtain ⟨⟨coins, U₀⟩, hc, hr₁⟩ := mem_lawWith_seq.1 hr
      obtain ⟨-, eU⟩ := mem_lawWith_sample.1 hc
      dsimp only at eU; subst eU
      obtain ⟨⟨⟨links, book⟩, U⟩, hy, hr⟩ := mem_lawWith_seq.1 hr₁
      obtain ⟨h1, h2⟩ := inside_tags (by decide) (path_admit _ n x M e a b coins (x.job, M) x.party) (P := Permit m)
        (fun a ha k sid i l y e => let ⟨_, h⟩ := ha k sid i l y e; h.elim) h.2 _ hy
      cases links with
      | none => rw [mem_lawWith_pure.1 hr]; exact ⟨h.1, h2⟩
      | some links =>
        obtain ⟨⟨u, U'⟩, hu, hr⟩ := mem_lawWith_seq.1 hr
        obtain rfl : U' = U := (mem_lawWith_sample.1 hu).2
        obtain ⟨⟨⟨⟨o, y⟩, book'⟩, U''⟩, hy, rfl⟩ := mem_lawWith_map.1 hr
        obtain ⟨⟨hd, f, rfl⟩, h4⟩ := inside_tags (by decide) (path_body n x M e links coins)
          (P := Permit m) (fun a ha k sid i l y e => let ⟨_, h⟩ := ha k sid i l y e; h.elim) h2 _ hy
        obtain ⟨gr, fi⟩ := dealt_moves (e := e) (h := hd) (f := f) h.1 hx (h1 rfl).1 (h1 rfl).2
        exact ⟨fi, fun a ha => (h4 a ha).mono h.1 gr fun _ => id⟩
    · rw [eq] at hr
      obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      have hp : (strict 2 m mv).proc = mv.proc := by unfold strict; split; rfl; exact sieve_proc ..
      obtain ⟨Y, hY⟩ := path_drive (enc := enc) (S := fun _ => True) (Γ := Γ) (H := H) (E := E) h.1 (strict 2 m mv)
        fun n M e a b e' => hm n M e a b (by unfold strict at e'; split at e'; exact e'; exact sieve_deal e')
      obtain ⟨mo, h4⟩ := inside_tags (by decide) hY (P := fun a => Permit m a ∨ ∀ k sid i l y, a = .inr (.tag k sid i l y) →
        ∃ k', Allowed enc (fun _ => True) m.state (strict 2 m mv) Y (.inr (.tag k' sid i l y))) (fun a ha => .inr ha)
        (fun a ha => .inl (h.2 a ha)) _ hy
      have op {c : Prop} [Decidable c] : ∀ n ∈ m.opened, n ∈ (if c then mv.proc :: m.opened else m.opened) :=
        fun n hn => by split_ifs <;> simp [hn]
      refine ⟨mo.fine, fun a ha => (h4 a ha).elim (fun h' => h'.mono h.1 mo.grows op) fun h' k sid i l c e => ?_⟩
      obtain ⟨_, x, hx, M, hM, rfl, h'⟩ := h' k sid i l c e
      obtain ⟨-, -, f3, f4⟩ := h.1 _ x hx
      have hd : m.state.dealer (x.job, M.1) x.party = some (_, x) := dealer_iff.2 ⟨(f3 M hM).1, hx, rfl, rfl, by rw [hM]; rfl⟩
      rcases h' with ⟨rfl, hk, hc⟩ | ⟨rfl, ht⟩
      · obtain ⟨w, hw, kp⟩ := mo.grows.dealer hd
        obtain ⟨w', hw', hs⟩ := mo.said c hc
        cases hw'.symm.trans (dealer_iff.1 hw).2.1
        have hk' : (x.keys i).isSome := hk
        exact .inr (.inr ⟨_, hw, hs, by rw [(kp.settled (f4 i hk')).2]; exact hk'⟩)
      · refine Permit.mono (m := m) (a := .inr (.tag k _ _ l c)) (fun _ _ _ _ _ e => ?_) h.1 mo.grows op _ _ _ _ _ rfl
        cases e
        by_cases ho : mv.proc ∈ m.opened
        · exact .inr (.inl ⟨_, (f3 M hM).1, hp ▸ ho⟩)
        · rw [hp] at hx
          rw [strict, if_neg (by simp [ho])] at ht
          exact (tested_sieve hx hM ht).imp id .inr
end Gyre.Records.Shape
