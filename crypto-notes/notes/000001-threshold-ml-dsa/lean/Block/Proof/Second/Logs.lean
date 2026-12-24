import Block.Proof.Second.Steps
/-! # What the log says -/
noncomputable section
namespace Block.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {g : Table} {Q : Caps} {w : Log (middle g Q)} {bad : ℕ → Prop} {J J' : Joint}

def said (w : Log (middle g Q)) : Said :=
  ⟨fun j c => ∃ n, w.Started j n c ∧ ∀ r, c = .sign r → ∃ y, w.Noted j n (.release y),
    fun h => ∃ c, (∃ i n aux k, w.Started i n (.keygen c aux) ∧ w.Noted i n (.key k)) ∧ (model g Q).Line w true ⟨h.key, c⟩ h⟩
structure Logged (g : Table) (Q : Caps) (bad : ℕ → Prop) (w : Log (middle g Q)) (J : Joint) : Prop where
  corrupt : w.Corrupt = bad
  once : ∀ i n c c', w.Started i n c → w.Started i n c' → c = c'
  noted : ∀ i n y, w.Noted i n y → (∃ k, y = .key k) ∨ (∃ k, y = .release k) → ∃ c, w.Started i n c
  born : ∀ i n c aux k, w.Started i n (.keygen c aux) → w.Noted i n (.key k) → J.p.key = some k ∧ ∃ sid, J.Named sid (.keygen c)
  signer : ∀ i n r y, w.Started i n (.sign r) → w.Noted i n (.release y) → i ∈ r.signers
theorem honest_iff (h : Holding τ) (c : ℕ) : (model g Q).Honest w h c ↔ ¬ w.Corrupt c :=
  ⟨fun q b => q.2 ⟨c, rfl, b, fun z => z.1⟩, fun q => ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, b, _⟩ => q (e ▸ b)⟩⟩
variable {i n : ℕ} {x : Command τ ⊕ In} {o : Option (ℕ × LateSeed × (Fin 21 → Fq))} {notes : List (Note τ)}
theorem started_add {j k c} : (w.add (.step i n x o notes)).Started j k c ↔ w.Started j k c ∨ (j = i ∧ k = n ∧ x = .inl c) := by
  simp only [Log.Started, Log.add, List.mem_cons, Event.step.injEq]
  exact ⟨fun ⟨a, b, q⟩ => q.symm.imp (fun q => ⟨a, b, q⟩) fun q => ⟨q.1, q.2.1, q.2.2.1.symm⟩,
    fun q => q.elim (fun ⟨a, b, q⟩ => ⟨a, b, .inr q⟩) fun q => ⟨o, notes, .inl ⟨q.1, q.2.1, q.2.2.symm, rfl, rfl⟩⟩⟩
theorem noted_add {j k y} : (w.add (.step i n x o notes)).Noted j k y ↔ w.Noted j k y ∨ (j = i ∧ k = n ∧ y ∈ notes) := by
  simp only [Log.Noted, Log.add, List.mem_cons, Event.step.injEq]
  exact ⟨fun ⟨a, b, c, q, m⟩ => q.symm.imp (fun q => ⟨a, b, c, q, m⟩) fun q => ⟨q.1, q.2.1, by rw [← q.2.2.2.2]; exact m⟩,
    fun q => q.elim (fun ⟨a, b, c, q, m⟩ => ⟨a, b, c, .inr q, m⟩) fun q => ⟨x, o, notes, .inl ⟨q.1, q.2.1, rfl, rfl, rfl⟩, q.2.2⟩⟩
theorem corrupt_add : (w.add (.step i n x o notes)).Corrupt = w.Corrupt := by
  funext j; simp [Log.Corrupt, Log.add]
theorem enough_of {h : Holding τ} {P : ℕ → Prop} {S : Finset ℕ} (sub : S ⊆ h.com.parties) (T : h.com.T ≤ #S)
    (all : ∀ j ∈ S, ¬ w.Corrupt j → P j) : (model g Q).Enough w h P :=
  T.trans (card_le_card fun j hj => mem_filter.2 ⟨sub hj, by
    by_cases c : w.Corrupt j
    exacts [.inr fun q => (honest_iff h j).1 q c, .inl (all j hj c)]⟩)
theorem line_add {h₀ h} (l : (model g Q).Line w true h₀ h) : (model g Q).Line (w.add (.step i n x o notes)) true h₀ h := by
  induction l with
  | first => exact .first
  | @next h new c' _ ag mem pt ih =>
    obtain ⟨aux, ag⟩ := ag
    obtain ⟨j, e, run, aux', a, b⟩ := pt
    refine .next ih ⟨aux, le_trans ag (card_le_card fun k hk => ?_)⟩ mem ⟨j, e, run, aux', started_add.2 (.inl a), noted_add.2 (.inl b)⟩
    refine mem_filter.2 ((mem_filter.1 hk).imp_right (Or.imp ?_ (mt fun q => ?_)))
    · rintro ⟨j, e, run, q⟩; exact ⟨j, e, run, started_add.2 (.inl q)⟩
    · rw [honest_iff] at q ⊢; rwa [corrupt_add] at q

/-- What the log will say once the step of `i` on `x` is in it. -/
def soon (w : Log (middle g Q)) (i : ℕ) (m : Machine) (x : Command τ ⊕ In) : Said :=
  ⟨fun j c => (said w).started j c ∨ (j = i ∧ x = .inl c ∧ ∀ r, c = .sign r → Takes m x), (said w).lined⟩
theorem le_soon (m) : (said w).Le (soon w i m x) := ⟨fun _ _ => .inl, fun _ => id⟩
theorem tried_le {s : Said} {P : Command τ → Prop} (h : ∀ j c, s.started j c → P c) (cap : (attempts P).encard ≤ Q.attempts) :
    s.tried.encard ≤ Q.attempts := 
  (Set.encard_le_encard (show s.tried ⊆ attempts P from fun _ ⟨a, b, c, j, q⟩ => ⟨a, b, c, h j _ q⟩)).trans cap
theorem extends_add {m} (L : w.Corrupt = bad) (rel : Takes m x → ∃ y, .release y ∈ notes) :
    Extends bad (soon w i m x) (said (w.add (.step i n x o notes))) i ((w.add (.step i n x o notes)).Started i n) notes := by
  have st j c (q : (soon w i m x).started j c) : (said (w.add (.step i n x o notes))).started j c := by
    rcases q with ⟨k, a, b⟩ | ⟨rfl, a, b⟩
    · exact ⟨k, started_add.2 (.inl a), fun r e => (b r e).imp fun _ q => noted_add.2 (.inl q)⟩
    · exact ⟨n, started_add.2 (.inr ⟨rfl, rfl, a⟩), fun r e => (rel (b r e)).imp fun _ q => noted_add.2 (.inr ⟨rfl, rfl, q⟩)⟩
  have ln h (q : (said w).lined h) : (said (w.add (.step i n x o notes))).lined h :=
    let ⟨c, ⟨a, b, d, k, e, f⟩, l⟩ := q; ⟨c, ⟨a, b, d, k, started_add.2 (.inl e), noted_add.2 (.inl f)⟩, line_add l⟩
  refine ⟨⟨st, ln⟩, fun k c aux a b => ⟨c, ⟨i, n, aux, k, b, noted_add.2 (.inr ⟨rfl, rfl, a⟩)⟩, .first⟩, fun h c aux a b mem l ag => ?_⟩
  obtain ⟨c₀, root, l⟩ := ln h l
  obtain ⟨sid, old, S, sub, T, all⟩ := ag
  refine ⟨c₀, root, .next l ⟨.reshare sid old S false, enough_of sub T fun j hj hon => ?_⟩ mem
    ⟨i, rfl, n, aux, b, noted_add.2 (.inr ⟨rfl, rfl, a⟩)⟩⟩
  obtain ⟨k, q, -⟩ := st j _ (all j hj (by rwa [corrupt_add, L] at hon))
  exact ⟨j, rfl, k, q⟩
theorem Logged.grows {c} (L : Logged g Q bad w J) (e : J.Grows g bad c J') : Logged g Q bad w J' :=
  { L with born := fun i n c aux k a b => (L.born i n c aux k a b).imp (e.key _) (.imp fun _ => .imp fun _ => e.named _ _) }
theorem Logged.add {s m m'} (L : Logged g Q bad w J') (new : x.isLeft → ∀ t, ¬ w.Started i n t)
    (sg : ∀ r, x = .inl (.sign r) → Takes m x → i ∈ r.signers) {o'}
    (D : Done g bad s i n ((w.add (.step i n x o notes)).Started i) (Takes m x) ((o', notes), m') J') :
    Logged g Q bad (w.add (.step i n x o notes)) J' := by
  have once j k c c' (a : (w.add (.step i n x o notes)).Started j k c) (b : (w.add (.step i n x o notes)).Started j k c') : c = c' := by
    rcases started_add.1 a with u | ⟨d1, d2, u⟩ <;> rcases started_add.1 b with v | ⟨e1, e2, v⟩
    · exact L.once _ _ _ _ u v
    · exact absurd (e1 ▸ e2 ▸ u) (new (v ▸ rfl) _)
    · exact absurd (d1 ▸ d2 ▸ v) (new (u ▸ rfl) _)
    · exact Sum.inl.inj (u.symm.trans v)
  have takes (t : Takes m x) : ∃ r, x = .inl (.sign r) := by
    unfold Takes at t; split at t; exacts [⟨_, rfl⟩, t.elim]
  have old {j k c y} (a : (w.add (.step i n x o notes)).Started j k c) (b : w.Noted j k y) (ky) : w.Started j k c :=
    let ⟨c', q⟩ := L.noted j k y b ky; once _ _ _ _ (started_add.2 (.inl q)) a ▸ q
  refine ⟨corrupt_add.trans L.corrupt, once, fun j k y a ky => ?_, fun j k c aux y a b => ?_, fun j k r y a b => ?_⟩
  · rcases noted_add.1 a with u | ⟨rfl, rfl, u⟩
    · exact (L.noted j k y u ky).imp fun _ q => started_add.2 (.inl q)
    · rcases ky with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · rcases (D.key z u).2 with ⟨_, _, q, -⟩ | ⟨_, _, _, q⟩ <;> exact ⟨_, q⟩
      · obtain ⟨r, e⟩ := takes (D.release.1 ⟨z, u⟩); exact ⟨_, started_add.2 (.inr ⟨rfl, rfl, e⟩)⟩
  · rcases noted_add.1 b with u | ⟨rfl, rfl, u⟩
    · exact L.born _ _ _ _ _ (old a u (.inl ⟨_, rfl⟩)) u
    · obtain ⟨key, ⟨sid, c', q, nm⟩ | ⟨_, _, _, q⟩⟩ := D.key y u <;> cases once _ _ _ _ a q
      exact ⟨key, sid, nm⟩
  · rcases noted_add.1 b with u | ⟨rfl, rfl, u⟩
    · exact L.signer _ _ _ _ (old a u (.inr ⟨_, rfl⟩)) u
    · have t := D.release.1 ⟨y, u⟩
      obtain ⟨r', e⟩ := takes t
      cases once _ _ _ _ a (started_add.2 (.inr ⟨rfl, rfl, e⟩))
      exact sg _ e t

/-- A forgery in the middle game is under the core's key, on a message that the core has not signed. -/
theorem fresh_of (L : Logged g Q bad w J) (F : J.Inv g bad Q (said w)) {f : Forgery τ} (born : w.Born f.origin)
    (new : (model g Q).New w w.Answered true 4 f) : J.p.key = some f.origin.key ∧ f.msg ∉ J.p.signed := by
  obtain ⟨_, -, i, -, n, aux, a, b⟩ := born.resolve_left id
  obtain ⟨key, sid₀, nm⟩ := L.born _ _ _ _ _ a b
  refine ⟨key, fun hm => ?_⟩
  obtain ⟨sid, old, h, S, z, k, d, all⟩ := F.started.signed _ hm
  obtain ⟨⟨c, ⟨i', n', aux', k', a', b'⟩, line⟩, key', -⟩ := F.started.old _ _ d old h (.inr ⟨_, _, rfl⟩)
  obtain ⟨-, sid₁, nm'⟩ := L.born _ _ _ _ _ a' b'
  obtain rfl := F.started.one _ _ _ _ nm nm'
  have e : (⟨h.key, c⟩ : Holding τ) = f.origin := by
    cases nm.unique nm'; rw [Option.some.inj (key'.symm.trans key)]
  have fit := F.started.fit _ _ d.1
  have did j (hj : j ∈ S) (hon : ¬ w.Corrupt j) : w.Answered j ⟨h, S, f.msg, .attempt sid k⟩ :=
    let ⟨run, q, r⟩ := all j hj (L.corrupt ▸ hon); let ⟨y, r⟩ := r _ rfl; ⟨y, j, rfl, run, q, r⟩
  refine new h (e ▸ line) ⟨⟨h, S, f.msg, .attempt sid k⟩, ⟨rfl, rfl⟩, enough_of fit.2.1 fit.2.2 did,
    fun j hj hon => did j hj ((honest_iff h j).1 hon), fun _ j _ ⟨y, j', e', run, q, r⟩ => ⟨e' ▸ L.signer _ _ _ _ q r, nofun⟩⟩
end Block.Middle.OnCore
