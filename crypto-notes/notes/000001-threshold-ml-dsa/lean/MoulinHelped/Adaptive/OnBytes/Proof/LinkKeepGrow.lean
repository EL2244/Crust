-- Counterpart under static corruption: `MoulinHelped.Proof.LinkKeepGrow`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepInv
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s s' s'' : Wires G} {σ σ' σ'' : Mach G}

structure Grows (s : Wires G) (σ : Mach G) (s' : Wires G) (σ' : Mach G) : Prop where
  hashes : (lg σ).hashes ⊆ (lg σ').hashes
  rosters : s.committees ⊆ s'.committees
  barred : s.barred ⊆ s'.barred
  recs : s.stored ⊆ s'.stored
  origins : origins s ⊆ origins s'
  fresh : ∀ l ∈ Keep.origins s', l ∈ Keep.origins s ∨ integer l.nonce ∉ σ.2.seen ∧ ∀ o ∈ Keep.origins s, o.first ≠ l.first
  replied : ∀ e < (wd σ).runs.length, Replied s e → Replied s' e
  kems : (sh σ).kems <+: (sh σ').kems
  pairs : (sh σ).pairs <+: (sh σ').pairs
  names : (sh σ).names <+: (sh σ').names
  cts : (sh σ).cts <+: (sh σ').cts
  edges : (sh σ).edges ⊆ (sh σ').edges
  made : (sh σ).made ⊆ (sh σ').made
  firsts : σ.2.firsts ⊆ σ'.2.firsts
  seen : σ.2.seen ⊆ σ'.2.seen
  seeded : σ.2.seeded ⊆ σ'.2.seeded
  early : (wd σ).tags ⊆ (wd σ').tags
  late : (lt σ).tags ⊆ (lt σ').tags
  passed : (wd σ).committed <+: (wd σ').committed
  runs : ∀ (e : ℕ) a, (wd σ).runs[e]? = some a → ∃ a' ∈ (wd σ').runs[e]?, a'.party = a.party ∧ a'.transcript.task = a.transcript.task ∧
    ∀ I, a.transcript.sid = some I → a'.transcript.sid = some I
  fallen : fl σ ⊆ fl σ'
  caps : (sh σ).caps <+: (sh σ').caps
  namesOf : (sh σ).namesOf <+: (sh σ').namesOf
  tried : (lg σ).tried ⊆ (lg σ').tried
theorem get_of_prefix {α : Type} {l l' : List α} (h : l <+: l') {n : ℕ} {a : α} (e : l[n]? = some a) : l'[n]? = some a := by
  obtain ⟨t, rfl⟩ := h; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
theorem Grows.refl (s : Wires G) (σ : Mach G) : Grows s σ s σ :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => .inl h, fun _ _ h => h, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
    List.prefix_rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, List.prefix_rfl,
    fun _ a h => ⟨a, h, rfl, rfl, fun _ h => h⟩, fun _ h => h, List.prefix_rfl, List.prefix_rfl, fun _ h => h⟩
theorem Grows.length (h : Grows s σ s' σ') : (wd σ).runs.length ≤ (wd σ').runs.length := by
  by_contra n
  obtain ⟨a', e, -⟩ := h.runs (wd σ').runs.length _ (List.getElem?_eq_getElem (by omega))
  simp at e
theorem Grows.trans (h : Grows s σ s' σ') (h' : Grows s' σ' s'' σ'') : Grows s σ s'' σ'' :=
  ⟨List.Subset.trans h.1 h'.1, List.Subset.trans h.2 h'.2, List.Subset.trans h.3 h'.3, List.Subset.trans h.4 h'.4, List.Subset.trans h.5 h'.5,
    fun l m => (h'.fresh l m).elim (h.fresh l) fun n => .inr ⟨fun u => n.1 (h.seen u), fun o m => n.2 o (h.origins m)⟩,
    fun e l r => h'.replied e (l.trans_le h.length) (h.replied e l r), h.8.trans h'.8, h.9.trans h'.9, h.10.trans h'.10,
    h.11.trans h'.11, List.Subset.trans h.12 h'.12, List.Subset.trans h.13 h'.13, List.Subset.trans h.14 h'.14, List.Subset.trans h.15 h'.15, List.Subset.trans h.16 h'.16, List.Subset.trans h.17 h'.17,
    List.Subset.trans h.18 h'.18, h.19.trans h'.19, fun e a m => by
      obtain ⟨b, m1, e1, e2, e3⟩ := h.runs e a m; obtain ⟨c, m2, f1, f2, f3⟩ := h'.runs e b m1
      exact ⟨c, m2, f1.trans e1, f2.trans e2, fun I u => f3 I (e3 I u)⟩,
    fun _ m => h'.fallen (h.fallen m), h.caps.trans h'.caps, h.namesOf.trans h'.namesOf, List.Subset.trans h.tried h'.tried⟩
variable (h : Grows s σ s' σ')
include h
theorem Hashed.mono {w p y} (u : Hashed σ w p y) : Hashed σ' w p y := h.hashes u
theorem Sealed.mono {t tr y c m y'} (u : Sealed σ t tr y c m y') : Sealed σ' t tr y c m y' := ⟨u.1, u.2.mono h⟩
theorem Home.mono {y ρ} (u : Home s y ρ) : Home s' y ρ := u.imp fun _ m => h.rosters m
theorem KeyHashed.mono {key y} (u : KeyHashed σ key y) : KeyHashed σ' key y := u.imp fun _ m => ⟨m.1, m.2.mono h⟩
theorem Holds.mono {key name ρ} (u : Holds s key name ρ) : Holds s' key name ρ := ⟨u.1, u.2.imp fun _ m => ⟨h.recs m.1, m.2⟩⟩
theorem Reads.mono {p t} (u : Reads s σ p t) : Reads s' σ' p t := by
  obtain ⟨l, v, kind, K, y, seats, name, more, ρ, e, hm, m⟩ := u
  refine ⟨l, v, kind, K, y, seats, name, more, ρ, e, hm.mono h, ?_⟩
  cases t with
  | keygen ρ' => exact m
  | batch S key K' => obtain ⟨a, b, c, d, x, e, f⟩ := m; exact ⟨a, b, c, d.mono h, x, e, f.mono h⟩
  | reshare S key ρ' => obtain ⟨a, b, d, n, x, e, f, f'⟩ := m; exact ⟨a, b, d.mono h, n, x, e, f.mono h, f'.mono h⟩
theorem Ctx.mono {l y} (u : Ctx σ l y) : Ctx σ' l y := by
  unfold Ctx at *; split_ifs at * with c
  exacts [u, u.mono h]
theorem Foreign.mono {y} (u : Foreign s σ y) : Foreign s' σ' y :=
  u.imp (·.imp fun _ m => ⟨m.1.mono h, h.barred m.2⟩) (·.imp fun _ m => ⟨m.1.mono h, m.2.imp (h.barred ·) (h.barred ·)⟩)
theorem Made.mono {l} (u : Made k s σ l) : Made k s' σ' l := by
  refine ⟨u.ok, u.seat, u.reads.mono h, ⟨u.nonce.1, h.seen u.nonce.2⟩, ?_, ⟨u.seeds.1, List.Subset.trans u.seeds.2.1 h.seeded, u.seeds.2.2⟩,
    fun j m => ⟨(u.sent j m).1, ?_⟩, u.own, fun c m => get_of_prefix h.namesOf (u.owner c m)⟩
  · obtain ⟨a, m, e1, e2⟩ := u.run; obtain ⟨b, m', f1, f2, -⟩ := h.runs _ a m; exact ⟨b, m', f1.trans e1, f2.trans e2⟩
  · exact (u.sent j m).2.imp (fun x => ⟨h.fallen x.1, x.2.imp fun _ => get_of_prefix h.kems⟩)
      (·.imp fun _ x => ⟨get_of_prefix h.kems x.1, get_of_prefix h.cts x.2.1, get_of_prefix h.caps x.2.2⟩)
theorem Inherits.mono {l} (u : Inherits s l) : Inherits s' l := fun j m n => (u j m n).imp fun _ x => ⟨h.recs x.1, x.2⟩
theorem Names.mono {j y v} (u : Names s σ j y v) : Names s' σ' j y v := by
  refine u.imp (·.imp fun _ m => ⟨h.origins m.1, m.2⟩) fun x => ⟨x.1, h.seen x.2.1, fun l ml e n => ?_⟩
  exact (h.fresh l ml).elim (fun o => x.2.2 l o e n) fun o => o.1 (n ▸ x.2.1)
theorem Chain.mono {t p nb rid y n tr st past} (u : Chain g s σ t p nb rid y n tr st past) : Chain g s' σ' t p nb rid y n tr st past := by
  induction u with
  | base b a r => exact .base b (a.mono h) ⟨r.1, r.2.mono h⟩
  | pass _ a b ih => exact .pass ih a b
  | view i live taken cs common nonces _ b c d z ih =>
    refine .view i live taken cs common nonces ih b (c.mono h) ?_ z
    split_ifs at * with e
    · refine ⟨d.1, fun j => ?_⟩
      have := d.2 j; split_ifs at * with m
      exacts [this.mono h, this]
    · exact d
  | wave ts msg _ a a' b c d z ih => exact .wave ts msg ih a a' b c (d.mono h) z
theorem Digests.mono {l d} (u : Digests g s σ l d) : Digests g s' σ' l d := ⟨u.1, u.2.1, u.2.2.imp fun _ m => m.mono h⟩
theorem Belongs.mono {c i j} (u : Belongs s σ c i j) : Belongs s' σ' c i j := by
  obtain ⟨o, m, j₀, m', e, f⟩ := u; exact ⟨o, h.origins m, j₀, m', get_of_prefix h.kems e, f⟩
theorem OpenOut.mono {x} (u : OpenOut s σ x) : OpenOut s' σ' x := by
  rcases u with ⟨i, j, y, lo, hi, e, f⟩ | ⟨o, m, j, m', c, y, ct, a, b⟩
  exacts [.inl ⟨i, j, y, lo, hi, e, f.mono h⟩, .inr ⟨o, h.origins m, j, m', h.fallen c, y, ct, a.mono h, b⟩]
theorem OpenOk.mono {x} (u : OpenOk s σ x) : OpenOk s' σ' x := u.imp (·.mono h) (·.imp fun _ m => ⟨h.edges m.1, m.2⟩)
theorem KeyedBy.mono {l j v c} (u : KeyedBy s σ l j v c) (same : ∀ b ∈ Keep.origins s', v = .inl b.first → b ∈ Keep.origins s) :
    KeyedBy s' σ' l j v c := by
  obtain ⟨y, ct, a, c1, c2, c3, c4, c5⟩ := u
  refine ⟨y, ct, a, c1.mono h, c2, get_of_prefix h.kems c3,
    c4.imp (fun x => ⟨x.1, x.2.imp fun _ m => ⟨h.edges m.1, m.2⟩⟩) (h.edges ·), c5.trans (not_congr ⟨?_, ?_⟩)⟩
  · exact fun ⟨b, m, r⟩ => ⟨b, h.origins m, r⟩
  · exact fun ⟨b, m, r⟩ => ⟨b, same b m r.1, r⟩
theorem pairOf_mono {l j v} (u : pairOf (sh σ) l j = some v) : pairOf (sh σ') l j = some v := get_of_prefix h.pairs u
theorem runOf_mono {l j v} (u : runOf (sh σ) l j = some v) : runOf (sh σ') l j = some v := by
  unfold runOf at *; split_ifs at * with c
  exact get_of_prefix h.names u
theorem KeysLost.mono {l j} (u : KeysLost s σ l j) : KeysLost s' σ' l j :=
  ⟨h.fallen u.1, u.2.1, u.2.2.1.imp fun _ x => ⟨pairOf_mono h x.1, fun c e => (x.2 c e).mono h⟩, fun p => (u.2.2.2 p).imp fun _ => runOf_mono h⟩
theorem Fell.keep (u : Fell k s σ) (q : Quiet s σ s' σ') : Fell k s' σ' := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := q
  simp only [part, Prod.mk.injEq] at q3
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := q3
  have en : Ends (sh σ') = Ends (sh σ) := by unfold Ends; rw [e2, e3]
  refine ⟨q1.trans (u.wire.trans q2.symm), q2 ▸ u.bears, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun w m => ?_⟩
  · rw [e1, q2]; exact u.down
  · rw [e2, e3, e4, e5, e6, e7]; exact u.lens
  · rw [e8, e1, en]; exact u.shown
  · rw [e9, e8, e10]; exact u.told
  · rw [e5, e10, e4, en]; exact u.pairs
  · rw [e7, e6, q4, e11, en]; exact u.names
  · rw [q5, e7, q4, e1, e6, e11, e8]; exact u.out
  · obtain ⟨a, b, y, my, c⟩ := u.wides w (q6 ▸ m)
    exact ⟨q4 ▸ a, fun o mo => b o (q7 o mo), y, h.firsts my, e6 ▸ c⟩
theorem Snap.mono {l} (u : Snap σ l) : Snap σ' l := u.imp fun _ m => ⟨h.firsts m.1, m.2⟩
theorem Numbers.mono {d key} (u : Numbers (wd σ) d key) : Numbers (wd σ') d key := by
  obtain ⟨I, m, a, b, c⟩ := u; obtain ⟨t, e⟩ := h.passed
  have l : key.runNo ≤ (wd σ).committed.length := by rw [b]; simpa using List.idxOf_le_length (a := I) (l := (wd σ).committed.map (·.1))
  refine ⟨I, m, ?_, ?_, ?_⟩
  · rw [← e, List.map_append]; exact List.mem_append_left _ a
  · rw [← e, List.map_append, List.idxOf_append_of_mem a]; exact b
  · rw [← e, List.take_append_of_le_length l]; exact c
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
