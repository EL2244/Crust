import Refine.Serac.Proof.Book.Orders
/-! # Join in the book -/
noncomputable section
namespace Refine.Serac.Model
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open _root_.MoulinCores (Book Call Act Item Hold Request Program Phase Code Counts Name Split)
open Refine.NunatakCores (Ident Stand)
open Common (Bytes)
variable {π : MoulinCores.Profile} {η : Naming π} {sh : key.Share} {j : π.Party} {C : Finset π.Party} {N : Counts} {B B' : Book π}
  {φ : Type} {ρ : φ → Flying} {m m' : Memory φ} {w : Option (ℕ × order.Order)} {o : order.Order} {n : ℕ}

theorem need_ok {p : Prop} {e : seed_engine.Abort} {u : Unit} (h : Refine.NunatakCores.need p e = .ok u) : p := by
  unfold Refine.NunatakCores.need at h; split_ifs at h with c; exact c
theorem orElse_ok {β : Type} {e : seed_engine.Abort} {x : Option β} {y : β} (h : orElse e x = .ok y) : x = some y := by
  cases x <;> simp_all [orElse]
theorem bind_ok {ε α β : Type} {x : Except ε α} {g : α → Except ε β} {y : β} (h : x >>= g = .ok y) : ∃ a, x = .ok a ∧ g a = .ok y := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩
/-- What the tests on a request give. -/
theorem admitted_ok {P : party.Party} {b : Bytes} {s q places} (h : admitted P b = .ok (s, q, o, places)) :
    Ordered P.share.group.profile o ∧ Chosen P.share.group.profile o.signers.val ∧
    (memory id P.pool).admits (named o) o.signers.val P.share.me.val = some places ∧
    ∀ c g, o.task = .Nonces c (some g) → ∃ x ∈ (memory id P.pool).pools, x.1 = bytes g.val ∧ x.2.1 = o.signers.val := by
  unfold admitted at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨r, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨o', ho, h⟩ := bind_ok h
  obtain ⟨_, hc, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨l, hl, h⟩ := bind_ok h
  cases h
  have od : Ordered P.share.group.profile o := by
    unfold orderOf at ho; split_ifs at ho with c
    cases ho; exact c.choose_spec.1
  refine ⟨od, (need_ok hc).1, ?_⟩
  unfold placesOf at hl
  cases t : o.task with
  | Attempts τ all =>
    simp only [t] at hl; split_ifs at hl
    exact ⟨orElse_ok hl, fun _ _ e => by cases e⟩
  | Kits c =>
    simp only [t] at hl; cases hl
    exact ⟨by rw [named_nil (by simp [t])]; rfl, fun _ _ e => by cases e⟩
  | Nonces c pool =>
    simp only [t] at hl
    obtain ⟨_, -, hl⟩ := bind_ok hl
    obtain ⟨_, hp, hl⟩ := bind_ok hl
    cases hl
    refine ⟨by rw [named_nil (by simp [t])]; rfl, fun _ g e => ?_⟩
    cases e
    obtain ⟨i, hi, x, hx, e⟩ := need_ok hp g rfl
    obtain ⟨y, hy, e'⟩ := pool_some hi
    rw [hy] at hx; cases hx
    exact ⟨_, List.mem_of_getElem? hy, e', e⟩

theorem takes_closes' (f : Fits η sh j C) (r : InBook η sh j ρ m w B) (t : Thins m m') : Takes C N (closes η j m m') B
    fun B' => InBook η sh j ρ m' w B' ∧ B'.requests = B.requests ∧ B'.status = B.status := by
  refine takes_shut (by obtain ⟨-, k, e, -⟩ := r.key; simp [show B.key = some k from e]) (fun x hx => ?_)
    ⟨r.thin f t, (shut_rest _).2.2.1, (shut_rest _).2.2.2.1⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx)
  obtain ⟨q, e, -⟩ := (r.attempts a ha).born.2
  simp [show B.requests[η.batch a.key.1]? = some q from e]
/-- One accepted act that calls neither the hash nor the vault. -/
theorem takes_act {P : Book π → Prop} {x : Act π} {l : List (Call π)} {k r} (hk : B.key = some k) (hr : B.requests[n]? = some r)
    (h : Always (fun y => y.1.isSome ∧ Takes C N l y.2 P) (B.act C N k.pk n r x)) : Takes C N (.act n x :: l) B P := by
  simp only [Takes, Book.step, hk, hr]; exact h

/-- The memory after lock, against the memory u in which only the attempts are closed. -/
structure Locks (m u l : Memory φ) (places : List ℕ) : Prop where
  same : l.attempts = u.attempts ∧ l.kits = u.kits ∧ l.pools = u.pools
  tied : Tied l
  items : ∀ (k : ℕ) (h : Kept), m.items[k]? = some h → ({ h with state := settle l.keys h.state } : Kept) ∈ u.items
  back : ∀ h' ∈ l.items, ∃ (k : ℕ) (h : Kept), m.items[k]? = some h ∧ h' = { h with state := if k ∈ places then .locked else settle l.keys h.state }
  gone : ∀ k ∈ places, ∀ h ∈ m.items[k]?, ∀ x, h.state = .bound x → x ∉ l.keys
theorem hold_settle {s : Stand} {keys : List Ident} (a : s ≠ .locked) (l : Memory φ) (e : l.attempts = m.attempts) (w') :
    hold η sh ρ l w' (settle keys s) = hold η sh ρ m w (settle keys s) := by
  cases s with
  | locked => exact absurd rfl a
  | free => rfl
  | bound x => by_cases c : x ∈ keys <;> simp only [settle, c, if_true, if_false, hold, e]
theorem settle_locked {s : Stand} {keys : List Ident} : settle keys s = .locked ↔ s = .locked := by
  cases s with
  | bound x => by_cases c : x ∈ keys <;> simp [settle, c]
  | _ => simp [settle]

/-- The reading after a lock, in a book B' that differs from B on carried items and on the status of batch n alone. -/
theorem locked_in {u l : Memory φ} {places : List ℕ} (f : Fits η sh j C) (r0 : InBook η sh j ρ m none B) (r : InBook η sh j ρ u none B')
    (k : Locks m u l places) (od : Ordered sh.group.profile o) (ch : Chosen sh.group.profile o.signers.val)
    (ad : m.admits (named o) o.signers.val j.val = some places) {D : Book π} (g : Lasts j B' D) (key : D.key = B'.key ∧ D.keyed = B'.keyed)
    (ph : D.phase = B'.phase ∧ D.releases = B'.releases)
    (held : ∀ y, D.held j y = if o.signers.val.testBit j.val ∧ (request η sh o).Carries y then some (.locked n) else B'.held j y)
    (work : o.signers.val.testBit j.val → (D.requests[n]? = some (request η sh o) ∧ D.status j n = .joined) ∧
      ∀ c pool, o.task = .Nonces c pool → Pooled η sh n pool) : InBook η sh j ρ l (some (n, o)) D := by
  obtain ⟨ad1, ad2⟩ := admits_some ad
  have free : ∀ h ∈ m.items, h.state ≠ .locked := fun h hh e => by obtain ⟨x, hx, -⟩ := r0.locked h hh e; cases hx
  have owns {i : ℕ} {h : Kept} (e : m.items[i]? = some h) (s : (signersOf h.item).testBit j.val) :=
    r.items _ (k.items i h e) s
  have carried' {i : ℕ} {h : Kept} (e : m.items[i]? = some h) (p : i ∈ places) :
      signersOf h.item = o.signers.val ∧ ∃ a ∈ named o, a[partOf h.item]? = some (some h.id) := by
    obtain ⟨h', e', ow, s⟩ := ad2 i p
    rw [e] at e'; cases e'
    obtain ⟨a, ha, z, -⟩ := mem_owed.1 ow
    exact ⟨s, a, ha, z⟩
  have placed {i : ℕ} {h : Kept} (e : m.items[i]? = some h) {x : Ident × ℕ} (ow : x ∈ owed (named o) o.signers.val j.val) (id : h.id = x.1) :
      i ∈ places := by
    obtain ⟨i', p, h', e', id', -⟩ := ad1 x ow
    have := (find_of_mem r0.tied e).symm.trans (id ▸ id' ▸ find_of_mem r0.tied e')
    cases this; exact p
  have nm (s : o.signers.val.testBit j.val) : ∀ x ∈ owed (named o) o.signers.val j.val, Named η sh j B' x.1 x.2 o.signers.val := fun x ow => by
    obtain ⟨i, -, h, e, id, pt, sg, -⟩ := ad1 x ow
    have := (owns e (by rw [sg]; exact s)).1
    rwa [id, pt, sg] at this
  refine ⟨by rw [key.1, key.2]; exact r.key, k.tied.1, fun h' hh x e => ⟨k.tied.2 h' hh x e, ?_⟩, fun h' hh e => ?_, fun h' hh s => ?_,
    fun x hx => ?_, fun x hx s => (r.pools x (k.same.2.2 ▸ hx) s).lasts g,
    fun a ha => (r.attempts a (k.same.1 ▸ ha)).lasts g (by rw [ph.1]) ph.2, fun x hx => ?_⟩
  · obtain ⟨i, h, hi, rfl⟩ := k.back h' hh
    dsimp only at e ⊢
    split_ifs at e
    exact (r.bound _ (k.items i h hi) x e).2
  · obtain ⟨i, h, hi, rfl⟩ := k.back h' hh
    dsimp only at e ⊢
    split_ifs at e with p
    · obtain ⟨s, a, ha, z⟩ := carried' hi p
      exact ⟨_, rfl, mem_carried.2 ⟨a, ha, _, z⟩, s⟩
    · exact absurd (settle_locked.1 e) (free h (List.mem_of_getElem? hi))
  · obtain ⟨i, h, hi, rfl⟩ := k.back h' hh
    obtain ⟨a1, a2, a3⟩ := owns hi s
    refine ⟨a1.lasts g, fun y hy => ?_, a3⟩
    have at' : At η sh h.id (partOf h.item) y := stands_iff.1 hy
    rw [held]
    dsimp only at s ⊢
    by_cases p : i ∈ places
    · obtain ⟨sg, a, ha, z⟩ := carried' hi p
      rw [if_pos ⟨sg ▸ s, (carries_iff f od).2 ⟨a, ha, _, _, z, at'⟩⟩, if_pos p]; rfl
    · rw [if_neg p, if_neg, a2 y hy, hold_settle (free h (List.mem_of_getElem? hi)) l k.same.1]
      rintro ⟨s', c⟩
      obtain ⟨a, ha, part, x, z, at''⟩ := (carries_iff f od).1 c
      have ow : (x, part) ∈ owed (named o) o.signers.val j.val := mem_owed.2 ⟨a, ha, z, fun _ => s'⟩
      exact p (placed hi ow (at'.unique f.batch at'' a1.placed (nm s' _ ow).placed).1)
  · obtain ⟨a1, a2⟩ := r.kits x (k.same.2.1 ▸ hx)
    refine ⟨a1.lasts g, ?_⟩
    rw [held, if_neg, a2]
    rintro ⟨-, c⟩
    obtain ⟨_, -, _, _, -, at'⟩ := (carries_iff f od).1 c
    exact At.not_kit at'
  · cases hx
    refine ⟨od, ch, fun s => ⟨(work s).1, fun y c => by rw [held, if_pos ⟨s, c⟩], fun x ow => ⟨(nm s x ow).lasts g, fun h' hh id => ?_⟩, (work s).2⟩⟩
    obtain ⟨i, h, hi, rfl⟩ := k.back h' hh
    exact if_pos (placed hi ow id)

theorem joins_holds : Joins := by
  intro π η P j C N B b s q o places n m f r ad pre
  obtain ⟨od, ch, ad, pool⟩ := admitted_ok ad
  rw [← f.holder.1] at ad
  refine ⟨?_, fun R W hB hp fi sg c hc => ?_⟩
  · obtain ⟨th, ti, it, gone⟩ := lock_spec r.tied places
    have k : Locks m { m.lock places with items := m.items.map fun h => { h with state := settle (m.lock places).keys h.state } }
        (m.lock places) places := ⟨⟨rfl, rfl, rfl⟩, ti, fun i h e => List.mem_map.2 ⟨h, List.mem_of_getElem? e, rfl⟩, fun h' hh => by
          rw [it] at hh
          obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hh
          exact ⟨i, _, List.getElem?_eq_getElem hi, rfl⟩, gone⟩
    refine takes_append ((takes_closes' f r th).mono fun B' ⟨r', rq, st⟩ => ?_)
    unfold asSigner
    split_ifs with sg
    swap
    · exact locked_in f r r' k od ch ad ⟨rfl, fun _ h => h⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun y => by simp [sg]) fun s => absurd s sg
    obtain ⟨hr, idle, pl⟩ := pre sg
    rw [← rq] at hr; rw [← st] at idle
    obtain ⟨-, key, hk, -⟩ := r'.key
    obtain ⟨ad1, -⟩ := admits_some ad
    have nm : ∀ x ∈ owed (named o) o.signers.val j.val, Named η P.share j B' x.1 x.2 o.signers.val ∧
        ∀ y, At η P.share x.1 x.2 y → B'.held j y = some .free := fun x ow => by
      obtain ⟨i, p, h, e, id, pt, sg', nl⟩ := ad1 x ow
      obtain ⟨a1, a2, -⟩ := r'.items _ (k.items i h e) (by rw [sg']; exact sg)
      refine ⟨by rwa [id, pt, sg'] at a1, fun y hy => ?_⟩
      rw [a2 y (stands_iff.2 (by rwa [id, pt]))]
      have : settle (m.lock places).keys h.state = .free := by
        cases hs : h.state with
        | locked => exact absurd hs nl
        | free => rfl
        | bound z => exact if_neg (gone i p h e z hs)
      exact congrArg (fun s => some (hold η P.share flying _ none s)) this
    refine takes_act hk hr ?_
    simp only [Book.act]
    rw [if_pos, always_map, always_pure]
    · refine ⟨rfl, locked_in f r r' k od ch ad ⟨rfl, fun i h => ?_⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun y => ?_) fun _ => ⟨⟨hr, ?_⟩, pl⟩⟩
      · have : i ≠ n := fun e => by rw [e, idle] at h; cases h
        simp [Book.setStatus, Book.mark, Function.update_of_ne this, h]
      · simp [Book.setStatus, Book.mark, sg]
      · simp [Book.setStatus]
    · refine ⟨Finset.mem_sdiff.2 ⟨(f.crew _ ch j).2 sg, f.holder.2⟩, idle,
        once f od sg (fun x ow => (nm x ow).1) (by rw [idle]; simp), fun y c => ?_⟩
      obtain ⟨a, ha, part, x, z, at'⟩ := (carries_iff f od).1 c
      obtain ⟨a1, a2⟩ := nm (x, part) (mem_owed.2 ⟨a, ha, z, fun _ => sg⟩)
      obtain ⟨q, e, cr⟩ := a1.request
      exact ⟨a2 y at', q, by rw [at'.batch]; exact e, by rw [cr]; rfl, fun _ _ => cr⟩
  · obtain ⟨hr, -, pl⟩ := pre sg
    simp only [MoulinCores.Wire.First.Desk.program, hB, hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc ⊢
    cases t : o.task with
    | Attempts => simp [request, t] at hc
    | Kits => simp [request, t] at hc
    | Nonces c' named' =>
      obtain ⟨g, hg, e⟩ := pl c' named' t fi
      cases hg
      obtain ⟨x, hx, e1, e2⟩ := pool c' g t
      obtain ⟨st, q, hq, pr, cr⟩ := r.pools x hx (by rw [e2]; exact sg)
      rw [hp, e, ← e1, show B.requests[η.batch x.1]? = some q from hq]
      exact ⟨by rw [Option.map_some, pr, cr, e2, ← hc.2]; rfl, st⟩

end Refine.Serac.Model
