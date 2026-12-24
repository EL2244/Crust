import MoulinUnaided.Proof.Whole.Channels.KeyEarlyInv
import MoulinUnaided.Proof.Whole.Committees.KeyEarlyBase
open Common
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
variable {G : Moulin.Engine.Setup} {T : Kinds} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {g : Ghost B.sight} {f : Prf G T} {tab : Slot N → Bytes}
  {text : Bool} {u : Notes N T} {z z' : B.sight.St} {v v' v'' : Vault N T} {F F' F'' : Table N T}

structure More (v : Vault N T) (F : Table N T) (v' : Vault N T) (F' : Table N T) : Prop where
  keys : v.keys <+: v'.keys
  sent : v.sent ⊆ v'.sent
  table : ∀ y a, F y = some a → F' y = some a
  host : v'.host = v.host
theorem More.refl (v : Vault N T) (F : Table N T) : More v F v F := ⟨List.prefix_rfl, fun _ h => h, fun _ _ h => h, rfl⟩
theorem More.trans (h : More v F v' F') (h' : More v' F' v'' F'') : More v F v'' F'' :=
  ⟨h.keys.trans h'.keys, fun _ hx => h'.sent (h.sent hx), fun y a hy => h'.table y a (h.table y a hy),
    h'.host.trans h.host⟩
theorem Vault.lt_of_key {h : ℕ} {k} (hk : v.key h = .inr k) : h < v.keys.length := by
  by_contra hl
  simp [Vault.key, List.getElem?_eq_none (not_lt.1 hl)] at hk
theorem key_of_prefix (hp : v.keys <+: v'.keys) {h : ℕ} (hl : h < v.keys.length) : v'.key h = v.key h := by
  obtain ⟨l, e⟩ := hp
  simp only [Vault.key, ← e, List.getD_append _ _ _ _ hl]
theorem More.key (h : More v F v' F') {n : ℕ} {k} (hk : v.key n = .inr k) : v'.key n = .inr k :=
  (key_of_prefix h.keys (Vault.lt_of_key hk)).trans hk
theorem More.isSome (h : More v F v' F') {y} (hy : (F y).isSome) : (F' y).isSome := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hy
  rw [h.table y a ha]; rfl
theorem table_update {y : Ora N T} {r : y.Reply} (hy : F y = none) (y' a) (h : F y' = some a) :
    Function.update F y (some r) y' = some a := by
  by_cases e : y' = y
  · subst e; rw [hy] at h; cases h
  · rw [Function.update_of_ne e, h]
theorem Vault.add_key (v : Vault N T) (b : Bool) (k) : (v.add b k).2.key v.keys.length = k := by simp [Vault.add, Vault.key]
theorem Vault.add_more (v : Vault N T) (b : Bool) (k) (F : Table N T) : More v F (v.add b k).2 F :=
  ⟨List.prefix_append _ _, fun _ h => h, fun _ _ h => h, rfl⟩
theorem Reads.more {k x r} (h : Reads f k x r F F') (v : Vault N T) : More v F v F' := by
  refine ⟨List.prefix_rfl, fun _ h => h, ?_, rfl⟩
  cases k with
  | inl b => rw [h.2]; exact fun _ _ h => h
  | inr k =>
    obtain ⟨-, rfl⟩ | ⟨e, rfl⟩ := h
    · exact fun _ _ h => h
    · exact table_update e
theorem Reads.holds {k : Known G T} {x r} (h : Reads f (.inr k) x r F F') : F' (.named k x) = some r := by
  obtain ⟨e, rfl⟩ | ⟨-, rfl⟩ := h
  · exact e
  · exact Function.update_self ..
theorem Reads.new {k x r} (h : Reads f k x r F F') {y} (hy : (F' y).isSome) : (F y).isSome ∨ ∃ k', k = .inr k' ∧ y = .named k' x := by
  cases k with
  | inl b => rw [h.2] at hy; exact .inl hy
  | inr k =>
    obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := h
    · exact .inl hy
    · by_cases e : y = .named k x
      · exact .inr ⟨k, rfl, e⟩
      · rw [Function.update_of_ne e] at hy; exact .inl hy
theorem Opens.more (h : Opens F F') (v : Vault N T) : More v F v F' := by
  refine ⟨List.prefix_rfl, fun _ h => h, ?_, rfl⟩
  obtain rfl | ⟨s, x, r, e, rfl⟩ := h
  · exact fun _ _ h => h
  · exact table_update e
theorem Opens.named (h : Opens F F') (k x) : F' (.named k x) = F (.named k x) := by
  obtain rfl | ⟨s, x, r, -, rfl⟩ := h
  · rfl
  · exact Function.update_of_ne (by nofun) ..
theorem Did.more {y : Svc N T} {r} (h : Did f tab y r v F v' F') (hy : ∀ a, y ≠ .bind a := by nofun) : More v F v' F' := by
  have add {b k} {r : ℕ} (e : (r, v') = v.add b k) : More v F v' F := by rw [show v' = _ from congrArg Prod.snd e]; exact v.add_more b k F
  have flag (p : Prop) : More v F (v.flag p).2 F := ⟨List.prefix_rfl, fun _ h => h, fun _ _ h => h, rfl⟩
  cases y with
  | pair => obtain ⟨⟨⟨b, k, e⟩, -⟩, h⟩ := h; exact h ▸ add e
  | bind => exact (hy _ rfl).elim
  | pairC => obtain ⟨⟨k, e⟩, h⟩ := h; exact (add e).trans (h.more _)
  | outside => exact h.1 ▸ h.2.more _
  | eval n x =>
    refine (h.1.more v).trans ?_
    rw [h.2]; split
    · exact ⟨List.prefix_rfl, List.subset_cons_self _ _, fun _ _ h => h, rfl⟩
    · exact .refl _ _
  | test =>
    obtain ⟨rfl, ⟨-, -, rfl⟩ | ⟨-, _, h, -⟩⟩ := h
    · exact .refl _ _
    · exact h.more _
  | agree => obtain ⟨rfl, rfl⟩ := h; exact flag _
  | lose => obtain ⟨rfl, rfl⟩ := h; exact flag _
  | read => obtain ⟨-, rfl, rfl⟩ := h; exact .refl _ _

variable (g) in
def SentOk (u : Notes N T) (z : B.sight.St) (v : Vault N T) (F : Table N T) (k : Known G T) (e : Heard G T) : Prop :=
  ∃ c t r, g.Is z c e.i t r ∧ g.root z e.d = some (t, r) ∧ v.key (u.key (.inl r) e.i e.j) = .inr k ∧
    B.sight.logged z e.i e.name e.d e.x ∧ (e.name ≠ .inl .one → g.met z c) ∧
    (e.name = .inl .one → e.i ∈ t.old → e.j ∈ (t.new \ G.C).erase e.i → (F (.named k (.encryption r e.i e.j))).isSome)
theorem SentOk.more {k e} (h : SentOk g u z v F k e) (hm : More v F v' F') : SentOk g u z v' F' k e := by
  obtain ⟨c, t, r, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨c, t, r, h1, h2, hm.key h3, h4, h5, fun a b c => hm.isSome (h6 a b c)⟩
theorem Inv.both (h : Inv g text u z v F) {c j t r i} (hc : g.Is z c j t r) (hm : g.met z c) (hi : i ∈ (crew t).erase j) :
    ∃ k, v.key (u.key (.inl r) j i) = .inr k ∧ v.key (u.key (.inl r) i j) = .inr k :=
  let ⟨k, hk, _⟩ := h.named c j t r hc i hi; ⟨k, hk, (h.met c j t r hc hm i hi).2 ▸ hk⟩
theorem Inv.more (h : Inv g text u z v F) (hm : More v F v' F') (calm : v'.lost = false)
    (sent : ∀ k e, (k, e) ∈ v'.sent → (k, e) ∈ v.sent ∨ SentOk g u z v' F' k e)
    (seals : ∀ k r i j, (F' (.named k (.encryption r i j))).isSome → (u.rings (.inl r, i)).isSome)
    (pads : ∀ k r, (F' (.named k (.pad r))).isSome ∨ (F' (.named k (.share r))).isSome → g.passed z r)
    (waves : ∀ k n d, (F' (.named k (.request n d))).isSome → (g.stored z n d).isSome) : Inv g text u z v' F' := by
  refine { h with
    calm, seals, pads, waves, named := ?_, records := ?_, met := ?_, sent := ?_, stored := ?_
    host := h.host.trans hm.host.symm }
  · intro c j t r hc i hi
    obtain ⟨k, h1, h2⟩ := h.named c j t r hc i hi
    exact ⟨k, hm.key h1, h2⟩
  · intro no a ha hr b hb
    obtain ⟨h0, k, h1, h2, h3⟩ := h.records no a ha hr b hb
    exact ⟨h0, k, hm.key h1, hm.key h2, h3⟩
  · intro c j t r hc hmet i hi
    obtain ⟨k, h1, h2⟩ := h.both hc hmet hi
    exact ⟨(h.met c j t r hc hmet i hi).1, (hm.key h1).trans (hm.key h2).symm⟩
  · exact fun k e he => (sent k e he).elim (fun he => SentOk.more (h.sent k e he) hm) id
  · intro ht n d π hπ
    obtain ⟨t, r, h1, hp, h2⟩ := h.stored ht n d π hπ
    refine ⟨t, r, h1, hp, fun a b h3 h4 h5 => ?_⟩
    obtain ⟨k, h6, h7⟩ := h2 a b h3 h4 h5
    exact ⟨k, hm.key h6, hm.table _ _ h7⟩
theorem Inv.quiet (h : Inv g text u z v F) (hm : More v F v' F') (calm : v'.lost = v.lost) (sent : v'.sent = v.sent)
    (table : ∀ k x, Watched x → (F' (.named k x)).isSome → (F (.named k x)).isSome) : Inv g text u z v' F' :=
  h.more hm (calm.trans h.calm)
    (fun _ _ he => .inl (sent ▸ he)) (fun k r i j hs => h.seals k r i j (table k _ trivial hs))
    (fun k r hs => h.pads k r (hs.imp (table k _ trivial) (table k _ trivial)))
    fun k n d hs => h.waves k n d (table k _ trivial hs)
theorem Inv.reads (h : Inv g text u z v F) {k x r} (hr : Reads f k x r F F') (hx : ¬ Watched x) : Inv g text u z v F' :=
  h.quiet (hr.more v) rfl rfl fun _ _ hw hs => (hr.new hs).elim id fun ⟨_, _, e⟩ => by
    cases e; exact (hx hw).elim
theorem Inv.opens (h : Inv g text u z v F) (ho : Opens F F') : Inv g text u z v F' :=
  h.quiet (ho.more v) rfl rfl fun k x _ hs => ho.named k x ▸ hs
theorem Inv.add (h : Inv g text u z v F) (b : Bool) (k) : Inv g text u z (v.add b k).2 F :=
  h.quiet (v.add_more b k F) rfl rfl fun _ _ _ h => h

theorem Inv.still (h : Inv g text u z v F) (hs : g.Still z z') : Inv g text u z' v F := by
  have is : g.Is z' = g.Is z := by funext c j t r; simp only [Ghost.Is, hs.born, hs.rid]
  refine { h with
    good := hs.good, rid := hs.rid ▸ h.rid, own := hs.born ▸ h.own, ring := is ▸ h.ring, once := is ▸ h.once
    named := is ▸ h.named, taken := is ▸ h.taken, met := is ▸ hs.met ▸ h.met, unmet := hs.rid ▸ hs.met ▸ h.unmet
    unborn := hs.rid ▸ hs.born ▸ h.unborn, passed := is ▸ hs.passed ▸ h.passed, pads := hs.passed ▸ h.pads
    waves := hs.stored ▸ h.waves, sent := ?_, stored := ?_ }
  · intro k e he
    obtain ⟨c, t, r, h1, h2, h3, h4, h5⟩ := h.sent k e he
    exact ⟨c, t, r, is ▸ h1, hs.root _ _ h2, h3, hs.logged _ _ _ _ h4, hs.met ▸ h5⟩
  · intro ht n d π hπ
    obtain ⟨t, r, h1, hp, h2⟩ := h.stored ht n d π (hs.stored ▸ hπ)
    exact ⟨t, r, hs.root _ _ h1, hs.passed ▸ hp, h2⟩
end MoulinUnaided.Whole.Pairwise.OnHosts
