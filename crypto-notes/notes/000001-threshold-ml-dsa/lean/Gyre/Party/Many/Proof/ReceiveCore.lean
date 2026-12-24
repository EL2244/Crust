import Gyre.Party.Many.Proof.ReceiveTyped
import Gyre.Party.Many.Proof.OuterJoinTools
/-! # A newcomer on bytes and its typed form take the same share -/
noncomputable section
namespace Gyre.Party.Many.Receive
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Records (Seeds Service Book Public)
open Gyre.Records.Typed (In Record Held everyone)
open Gyre.Reshare (pick)
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table} {pub : Public p.N (primitives p κ K)}
  {c next : Committee} {r n : Record p (primitives p κ K)} {j : Party p} {old : Sharing} {u : Bytes} {cs : Unread}

/-! ## Names -/
theorem purpose_eq (S : Seated gt gp pub c r) : c.purpose (seen κ gt gp) = digestBytes (purposeOf gt r) :=
  (seen_purpose S.formed).trans (by rw [S.eq]; rfl)
theorem name_eq (S : Seated gt gp pub c r) : c.name (seen κ gt gp) = digestBytes (nameOf gt r) :=
  (seen_record S.valid).trans (by rw [purpose_eq S, digest_back, S.eq]; rfl)
theorem task_eq (S : Seated gt gp pub c r) (N : Seated gt gp pub next n) (e : next.origin = old.name) :
    ((Job.reshare old.name next cs).task c wd (some old)).name (seen κ gt gp) = digestBytes (gt (.hash (.task (.reshare n.origin (byte cs.1, byte cs.2)) (nameOf gt r)
      (some (gt (.hash (.key old.rho old.t)))) (some (nameOf gt n))))) := by
  rw [seen_reshare c _ next _ (e ▸ N.formed.2.1), name_eq S, name_eq N, digest_back, digest_back, ← e, show n.origin = digestOf next.origin from N.eq ▸ rfl]
theorem made_eq (long : 128 ≤ u.length) (rho t) : (made (seen κ gt gp) (u.take 64) (cut u 64 64) rho t).name =
    digestBytes (gt (.hash (.name (digestOf (u.take 64)) (digestOf (cut u 64 64)) (gt (.hash (.key rho t)))))) := by
  have s₁ : (u.take 64).length = 64 := by rw [List.length_take]; omega
  have s₂ : (cut u 64 64).length = 64 := cut_fits (by omega)
  simp only [made, seen_keyName]
  exact seen_digest (by simp only [raw, digest_whole s₁, digest_whole s₂]; rfl) trivial (by simp [s₁, s₂])
theorem outside (S : Seated gt gp pub c r) (hj : j ∉ r.com.members) : num r.com j = 0 := by
  rw [S.eq] at hj ⊢; exact num_outside (π := primitives p κ K) hj
theorem place_eq (N : Seated gt gp pub next n) (hj : j ∈ n.com.members) : (everyone n.com).idxOf j = num n.com j - 1 := by
  have lt := List.idxOf_lt_length_of_mem (Records.Typed.mem_everyone.2 hj)
  have := congrArg (·[(everyone n.com).idxOf j]?) N.all
  simp only [List.getElem?_map, List.getElem?_eq_getElem lt, List.getElem_idxOf, Option.map_some, Committee.all, upTo] at this
  obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 this.symm
  rw [← e, List.getElem_range']; omega
theorem gave_iff (S : Seated gt gp pub c r) (hj : j ∈ r.com.members) (d σ) :
    gave pub r j d σ ↔ c.signed (seen κ gt gp) (num r.com j) "gyre/given" (digestBytes d) σ := by
  have : c.signed (seen κ gt gp) (num r.com j) "gyre/given" (digestBytes d) σ ↔ κ.verify (c.keys.getD (num r.com j - 1) []) (enc (.given, d)) σ :=
    and_iff_right (by simp [text])
  rw [this, gave]
  split_ifs with hC
  · rw [S.vk hj]; exact ⟨fun ⟨_, e, k⟩ => Option.some.inj e ▸ k, fun k => ⟨_, rfl, k⟩⟩
  · rw [S.honest hj hC]

/-! ## The share -/
variable {v : Locks p K} {dec : Decoder} {givers : List ℕ}
/-- The typed newcomer reads the gifts that open on bytes. -/
theorem lists (sz : Sizes κ) (S : Seated gt gp pub c r) (N : Seated gt gp pub next n) (e : next.origin = old.name) (hj : j ∈ n.com.members)
    (a : Fin K) (w R) (long : 128 ≤ u.length) (hg : parties u 128 c.all = some givers)
    (len : u.length = 129 + givers.length * (1 + giftSize next.keys.length)) :
    Lists r.com (unpadded gt (List.ofFn (v.kem a)) r.com (num n.com j) (digestOf (u.take 64)) (digestOf (cut u 64 64))
      (passing gt (gave pub r) r.com ((everyone n.com).idxOf j) (gt (.hash (.task (.reshare n.origin (byte cs.1, byte cs.2)) (nameOf gt r)
        (some (gt (.hash (.key old.rho old.t)))) (some (nameOf gt n))))) (digestOf (u.take 64)) (digestOf (cut u 64 64))
        (giftsIn κ K r.com next.keys.length givers u)))
      (opening (ora κ gt gp v next a w R) ((Job.reshare old.name next cs).task c wd (some old)) next.keys.length (num n.com j) [] givers u) := by
  obtain ⟨-, -, -, rise, mem⟩ := parties_some hg
  have seed : (ora κ gt gp v next a w R).linkKemSeed [] = List.ofFn (v.kem a) := by
    simp only [Drawn.oracles, nth, a.isLt, dif_pos]
  refine lists_of S.ok (rise.imp ne_of_lt) (fun i hi => S.onto (mem i hi).2.2) (fun i hi => (mem i hi).1) (fun _ => outside S) fun i => ?_
  rw [place_eq N hj, ← seed]
  have O : Opens gt (ora κ gt gp v next a w R) := ⟨@seen_digest _ _ _ _ gt gp, fun k sid V _ _ _ hi hl ct => seen_give k sid hi hl V ct, rfl⟩
  have G : ∀ i ∈ r.com.members, ∀ d σ, gave pub r i d σ ↔ c.signed (ora κ gt gp v next a w R) (num r.com i) "gyre/given" (digestBytes d) σ :=
    fun _ hi => gave_iff S hi
  exact read_eq sz O (by rw [seed, List.length_ofFn]) ((task_congr (O := ora κ gt gp v next a w R) (O' := seen κ gt gp) (by simp only [Drawn.oracles]) _).trans (task_eq S N e))
    G (fun _ => outside S) (fun i hi => ⟨(mem i hi).1, (mem i hi).2.1⟩) (mem_all.1 (N.mem.1 hj)) N.seatable.short long len i
/-- The decoder meets its specification on the gifts that open. -/
theorem decodes (good : Decoder.Good dec) {O x m i link} (S : Seated gt gp pub c r) (hg : parties u 128 c.all = some givers) :
    Decodes r.com.f 1280 (opening O x m i link givers u) (dec c.f 1280 (opening O x m i link givers u)) := by
  obtain ⟨-, -, -, rise, mem⟩ := parties_some hg
  have := S.valid.2.1; have := S.valid.2.2.1; have := S.seatable.short
  rw [S.f]
  exact good _ _ ((rise.imp ne_of_lt).sublist opening_sub)
    (fun a ha => ⟨(mem _ (mem_opening.1 ha).1).2.1, unwrap_length (mem_opening.1 ha).2⟩) (by omega)

/-! ## The disks -/
variable {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {z : Seeds p.N (primitives p κ K)} {x : Drawn.State p} {d : Desk p} {s : TS p κ K}
  {b : Book p.N (primitives p κ K)}
/-- Both sides find the same origin. -/
theorem origin (m : Mirror H E Ends gt gp v z x d s b) (ends : Ends old.rho) {o : Digest} (ho : digestBytes o = old.name) :
    let k := x.disk.find? (·.held.sharing = old)
    let k' := (s.disk.map (·.1)).find? fun h => h.name = o ∧ (h.rho, h.t) = (old.rho, old.t)
    k.elim old.name (·.root) = digestBytes (k'.elim o (·.root)) ∧ (k.elim True (·.fit) ↔ k'.elim True (·.fit)) := by
  intro k k'
  have e : k' = ((s.disk.filter fun k => Ends k.1.rho).find? fun h => h.1.name = o ∧ (h.1.rho, h.1.t) = (old.rho, old.t)).map (·.1) := by
    simp only [k', List.find?_map, List.find?_filter]
    refine congrArg (fun f => (List.find? f s.disk).map _) (funext fun h => ?_)
    simp only [Function.comp, decide_eq_true_eq, decide_eq_decide]
    exact ⟨fun q => ⟨(Prod.mk.inj q.2).1 ▸ ends, q⟩, And.right⟩
  have := find_both m.shares (P := (·.held.sharing = old)) (P' := fun h => h.1.name = o ∧ (h.1.rho, h.1.t) = (old.rho, old.t)) (fun a a' q => by
    rw [decide_eq_decide, q.key.1, ← digestBytes_inj, ho]
    exact ⟨fun w => w ▸ ⟨rfl, rfl⟩, fun ⟨w₁, w₂⟩ => by rw [w₁, (Prod.mk.inj w₂).1, (Prod.mk.inj w₂).2]⟩)
  rw [e]
  change Option.Rel _ k _ at this
  generalize k = a, List.find? _ (List.filter _ _) = a' at this
  cases this
  exacts [‹ShareMirror ..›.root, ⟨ho.symm, .rfl⟩]
/-- A new share on the three disks. -/
theorem arrive (m : Mirror H E Ends gt gp v z x d s b) {k k'} (q : ShareMirror gt gp z.public s.seeds k k') (ends : Ends k'.1.rho)
    (fit : k'.1.fit → k'.1.record.com.Fit)    (new : ¬ x.had (·.sharing) k.party k.held.sharing.name) (titled : Titled gt gp d.kept k'.1) (filed : Filed gt gp d.kept k.record) :
    Mirror H E Ends gt gp v z { x with disk := x.disk ++ [k] } { d with disk := d.disk ++ [k.shade] } { s with disk := s.disk ++ [k'] } b :=
  { m with
    disk := ⟨by simp only [m.disk.1, List.map_append, List.map_singleton], m.disk.2⟩
    shares := by
      simp only [List.filter_append, List.filter_cons_of_pos (p := fun k : Held p (primitives p κ K) × Vec 5 Fq => Ends k.1.rho) (decide_eq_true ends)]
      exact List.rel_append m.shares (.cons q .nil)
    once := fun i h hi gone l lt h' hl e => by
      have le : i < x.disk.length + 1 := by simpa using (List.getElem?_eq_some_iff.1 hi).1
      rw [Option.mem_def, List.getElem?_append_left (by omega)] at hl
      rcases Nat.lt_succ_iff_lt_or_eq.1 le with a | rfl
      · exact m.once i h (by rwa [Option.mem_def, List.getElem?_append_left a] at hi) gone l lt h' hl e
      · cases List.getElem?_concat_length.symm.trans hi
        exact fun w => new ⟨h', List.mem_of_getElem? hl, e, w⟩
    sound := fun y hy => (List.mem_append.1 hy).elim (m.sound y) fun e => List.mem_singleton.1 e ▸ ⟨q.record.ok, fit⟩
    signs := fun y hy a ha => let ⟨h, hh, e⟩ := m.signs y hy a ha; ⟨h, List.mem_append_left _ hh, e⟩
    kept := ⟨fun y hy => (List.mem_append.1 hy).elim (m.kept.1 y) fun e => List.mem_singleton.1 e ▸ titled, m.kept.2⟩
    filed := ⟨fun y hy => (List.mem_append.1 hy).elim (m.filed.1 y) fun e => List.mem_singleton.1 e ▸ filed, m.filed.2⟩ }
end Gyre.Party.Many.Receive
