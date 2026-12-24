import Refine.Serac.Proof.Once.Tidy
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical Memory
open Refine.NunatakCores (Ident Stand out out_map mem_out mem_out_of_ne not_mem_out)
open Common (Bytes)

variable {φ : Type} {j : ℕ} {m m' : Memory φ} {w : Option order.Order}
namespace Tidy
def Tied (m : Memory φ) : Prop := ∀ h ∈ m.items, ∀ x, h.state = .bound x → ∃ a ∈ m.attempts, a.key = x ∧ h.id ∈ a.names
theorem Tied.ready (t : Tied m) (names S g x) : Tied (ready names S g m x) := by
  obtain ⟨a, -⟩ := binds_spec (N := fun key y => key = (g, x.2) ∧ y ∈ namesOf names g x.2) (g, x.2) x.1.void (namesOf names g x.2).zipIdx
    (fun y hy => ⟨rfl, List.fst_mem_of_mem_zipIdx hy⟩) (m, ¬ x.1.void)
  rw [ready_eq]
  split
  · intro h hh y e
    obtain ⟨k, hk, e1, -, s | s | ⟨key, ⟨rfl, c⟩, s⟩⟩ := a.items h hh
    · obtain ⟨b, hb, c⟩ := t k hk y (s ▸ e)
      exact ⟨b, List.mem_append_left _ hb, c.1, e1 ▸ c.2⟩
    · simp [e] at s
    · exact ⟨_, List.mem_append_right _ List.mem_cons_self, by simpa [e, fresh] using s.symm, e1 ▸ c⟩
  · intro h hh y e
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hh
    rw [Kept.freed_state] at e
    split at e
    · cases e
    obtain ⟨k, hk, e1, -, s | s | ⟨key, ⟨rfl, -⟩, s⟩⟩ := a.items u hu
    · obtain ⟨b, hb, c⟩ := t k hk y (s ▸ e)
      exact ⟨b, hb, c.1, by simpa [e1] using c.2⟩
    · simp [e] at s
    · contradiction
theorem Tied.pass (t : Tied m) (names S made) : Tied (m.pass names S made) := by
  have s : ∀ (l : List (attempts.Attempt × ℕ)) (m : Memory φ), Tied m → Tied (l.foldl (Memory.ready names S (bytes made.digest.val)) m) :=
    fun l => by induction l with
      | nil => exact fun _ t => t
      | cons x l ih => exact fun m t => ih _ (t.ready _ _ _ _)
  intro h hh y e
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hh
  rw [Kept.freed_state] at e
  split at e
  · cases e
  refine (s _ { m with items := m.items ++ brought made } (fun k hk z c => ?_) u hu y e).imp fun _ c => ⟨c.1, c.2.1, by simpa using c.2.2⟩
  rcases List.mem_append.1 hk with d | d
  · exact t k d z c
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 d
    cases c
theorem mem_owed {names : List (List (Option Ident))} {S k part : ℕ} {x : Ident} (hS : S.testBit j)
    (e : (names.getD k [])[part]? = some (some x)) : (x, part) ∈ owed names S j := by
  have hk : names.getD k [] ∈ names := by
    by_contra c
    rw [List.getD_eq_getElem?_getD] at c e
    cases d : names[k]? with
    | none => simp [d] at e
    | some a => exact c (by simpa [d] using List.mem_of_getElem? d)
  exact List.mem_flatMap.2 ⟨_, hk, List.mem_filterMap.2 ⟨(some x, part), by simpa [List.mem_zipIdx_iff_getElem?] using e, by simp [hS]⟩⟩
theorem namesOf_at {names : List (List (Option Ident))} {g : Bytes} {k part : ℕ} {x : Ident} (e : (namesOf names g k)[part]? = some x) :
    (names.getD k [])[part]? = some (some x) ∨
      (names.getD k [])[part]? = some none ∧ x = (g, k * ((names.getD k []).length - 1) + part - 1) := by
  rw [namesOf, List.getElem?_mapIdx] at e
  obtain ⟨y, c, rfl⟩ := Option.map_eq_some_iff.1 e
  cases y
  exacts [.inr ⟨c, rfl⟩, .inl c]
theorem pass {p : profile.Profile} {o : order.Order} {made : attempts.Made} (t : Tidy j m (some o)) (ho : Ordered p o) (hm : FitMade p j o made)
    (hg : m.New (bytes made.digest.val)) : Tidy j (m.pass (named o) o.signers.val made) none ∧
      ∀ h ∈ m.items, h.state ≠ .locked → h ∈ (m.pass (named o) o.signers.val made).items := by
  have old {h : Kept} (hh : h ∈ m.items) : h.id.1 ≠ bytes made.digest.val := hg.2.1 _ (by simp only [List.mem_append]; exact .inl (.inl (.inl (List.mem_map_of_mem hh))))
  have sign {x} (hx : x ∈ made.attempts.val.zipIdx) : o.signers.val.testBit j := (hm.attempts.2 _ (List.fst_mem_of_mem_zipIdx hx)).2
  refine ⟨⟨pass_apart t.apart _ _ _ (fun x hx => hg.2.1 x (List.mem_append_left _ (List.mem_append_left _ hx))) hm.new.1,
    fun a ha h' hh part e => ?_, Tied.pass t.bound _ _ _, fun h hh e => ((pass_spec _ _ m made).2.1 h hh e).elim, by simp, by simp⟩, fun h hh s => ?_⟩
  · obtain ⟨h, c, e1, e2, -⟩ := pass_items _ _ m made h' hh
    rw [e2]
    rw [e1] at e
    rcases pass_attempts _ _ m made a ha with d | ⟨x, hx, rfl⟩
    · rcases c with c | ⟨y, -, rfl⟩
      · exact t.serve a d h c part e
      · exact (hg.2.1 _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, d, List.mem_of_getElem? e⟩)) rfl).elim
    · rcases namesOf_at e with d | ⟨d, e3⟩
      · obtain ⟨k, hk, e4, -, e5⟩ := t.held o rfl _ (mem_owed (sign hx) d)
        rcases c with c | ⟨y, -, rfl⟩
        · exact t.apart.same hk c e4 ▸ e5
        · exact (old hk (congrArg Prod.fst e4)).elim
      · rcases c with c | ⟨y, hy, rfl⟩
        · exact (old c (congrArg Prod.fst e3)).elim
        · obtain ⟨s1, s2, -⟩ := hm.new.2 y hy
          have lt : x.2 < (named o).length := (by simpa using List.snd_lt_of_mem_zipIdx hx : x.2 < _).trans_le hm.attempts.1
          obtain ⟨l1, l2⟩ := ho.parts _ (List.getElem_mem lt)
          rw [List.getD_eq_getElem _ _ lt] at d e3
          have l3 := (List.getElem?_eq_some_iff.1 d).1
          have l4 : part ≠ 0 := by rintro rfl; exact l2 (by simp [d])
          have e4 : y.1.val = stages p * x.2 + (part - 1) := by
            have := congrArg Prod.snd e3
            simp only [l1, Nat.add_sub_cancel_left, Nat.mul_comm x.2] at this
            omega
          refine ⟨?_, congrArg (·.val) s2⟩
          show 1 + y.2.stage.val = part
          rw [s1, e4, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          omega
  · refine List.mem_map.2 ⟨h, (readies_spec (named o) o.signers.val _ (n := made.attempts.val.length) made.attempts.val.zipIdx.reverse
      (fun x hx => by simpa using List.snd_lt_of_mem_zipIdx (List.mem_reverse.1 hx)) { m with items := m.items ++ brought made }).2.1 h
      (List.mem_append_left _ hh) fun x hx => ⟨fun c => ?_, fun c => ?_⟩, Kept.freed_of_ne s⟩
    · obtain ⟨part, e⟩ := List.getElem?_of_mem c
      rcases namesOf_at e with d | ⟨-, d⟩
      · obtain ⟨k, hk, e4, e5, -⟩ := t.held o rfl _ (mem_owed (sign (List.mem_reverse.1 hx)) d)
        exact s (t.apart.same hk hh e4 ▸ e5)
      · exact old hh (congrArg Prod.fst d)
    · obtain ⟨a, ha, e, -⟩ := t.bound h hh _ c
      exact hg.2.1 a.key (by simp only [List.mem_append]; exact .inl (.inl (.inr (List.mem_map_of_mem ha)))) (congrArg Prod.fst e)

theorem nodup_fresh {α : Type} {l : List Ident} {g : Bytes} (hl : l.Nodup) (hg : ∀ x ∈ l, x.1 ≠ g) (n : List α) :
    (l ++ n.zipIdx.reverse.map fun x => (g, x.2)).Nodup := by
  refine List.nodup_append.2 ⟨hl, List.Nodup.of_map (·.2) ?_, fun x hx y hy c => ?_⟩
  · rw [List.map_map, List.map_reverse, List.nodup_reverse]
    exact (List.zipIdx_map_snd 0 n).symm ▸ List.nodup_range'
  · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    exact hg x hx (c ▸ rfl)
theorem nonces (t : Tidy j m none) {g : Bytes} (hg : m.New g) (l : List items.Nonce) (pool) :
    Tidy j { m with items := m.items ++ l.zipIdx.reverse.map fun x => ⟨(g, x.2), .Nonce x.1 pool, .free⟩ } none := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := t.apart
  have split {h : Kept} (hh : h ∈ m.items ++ l.zipIdx.reverse.map fun x => (⟨(g, x.2), .Nonce x.1 pool, .free⟩ : Kept)) :
      h ∈ m.items ∨ h.id.1 = g ∧ h.state = .free := (List.mem_append.1 hh).imp_right fun c => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 c
    exact ⟨rfl, rfl⟩
  refine ⟨⟨?_, h2, h3, h4, h5, fun h hh x e => ?_⟩, fun a ha h hh part e => ?_, fun h hh x e => ?_, fun h hh e => ?_, by simp, by simp⟩
  · simpa only [names, List.map_append, List.map_map, Function.comp_def] using
      nodup_fresh h1 (fun x hx => hg.2.1 x (by simp only [List.mem_append]; exact .inl (.inl (.inl hx)))) l
  · exact (split hh).elim (h6 h · x e) fun c => by simp [e] at c
  · exact (split hh).elim (t.serve a ha h · part e) fun c =>
      (hg.2.1 _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, List.mem_of_getElem? e⟩)) c.1).elim
  · exact (split hh).elim (t.bound h · x e) fun c => by simp [e] at c
  · exact (split hh).elim (t.locked h · e) fun c => by simp [e] at c
theorem kits (t : Tidy j m none) {g : Bytes} (hg : ∀ x ∈ m.kits.map (·.1), x.1 ≠ g) (l : List items.Kit) :
    Tidy j { m with kits := m.kits ++ l.zipIdx.reverse.map fun x => ((g, x.2), x.1) } none := by
  obtain ⟨h1, h2, h3⟩ := t.apart
  exact ⟨⟨h1, by simpa only [List.map_append, List.map_map, Function.comp_def] using nodup_fresh h2 hg l, h3⟩, t.serve, t.bound, t.locked, by simp, by simp⟩
theorem pools (t : Tidy j m none) {g : Bytes} (hg : ∀ x ∈ m.pools, x.1 ≠ g) (y) : Tidy j { m with pools := m.pools ++ [(g, y)] } none := by
  obtain ⟨h1, h2, h3, h4⟩ := t.apart
  refine ⟨⟨h1, h2, ?_, h4⟩, t.serve, t.bound, t.locked, by simp, by simp⟩
  rw [List.map_append]
  refine List.nodup_append.2 ⟨h3, by simp, fun x hx z hz c => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
  exact hg u hu (c.trans (by simpa using hz))
end Tidy

theorem Proof.tidies_holds : Tidies := fun _ _ _ _ => ⟨Tidy.empty, fun t => ⟨t.closeFlights, t.fail, fun e x => (e ▸ t).dropNamed x,
  fun _ _ ho _ a b c => Tidy.pass (Option.mem_def.1 ho ▸ t) a b c⟩⟩

end Refine.Serac
