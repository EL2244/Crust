import Gyre.Party.Proof.Lists
import Gyre.Party.Proof.Owns
import Refine.Gyre.Proof.Border
import Refine.Gyre.Proof.Held
import Refine.Gyre.Statement.Game
import Fips204.Proof.RoundTrips
import Common.Oracle
/-! # The calls of the code as a machine give what the specification gives -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical Common gyre Rust
open _root_.Gyre

theorem got_spec {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ x => P x ⦄) : ∃ x, got r = some x ∧ P x := by
  obtain ⟨x, e, -⟩ := spec_imp_exists h
  have hx : ∃ x, r = .ok x := ⟨x, e⟩
  refine ⟨hx.choose, dif_pos hx, ?_⟩
  rw [hx.choose_spec] at h
  exact (spec_ok _).1 h
theorem pick_some {α : Type} {P : α → Prop} (h : ∃ x, P x) : ∃ x, pick P = some x ∧ P x := ⟨h.choose, dif_pos h, h.choose_spec⟩
theorem values_eq {n : ℕ} {l : List U32} {v : Fin n → Fq} (h : Holds l (List.ofFn v)) :
    (fun i : Fin n => ((l.getD i 0#u32).val : Fq)) = v := by
  funext i
  obtain ⟨e, hp⟩ := holds_ofFn.1 h
  have := (hp i i.isLt).2
  rw [List.getElem!_eq_getElem?_getD] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (e ▸ i.isLt)] at *
  simpa [Circuit.nth] using this
theorem sharing_eq {s : task.Sharing} {m : Party.Sharing} (h : SharingIs s m) : sharing s = m := by
  obtain ⟨rho, t, n⟩ := m
  have h1 : Rust.fixed 32 s.key.rho.val = rho := by rw [Rust.fixed, h.1.seed, fix_ofFn]
  rw [sharing, h1, values_eq h.1.vector, h.2]
theorem share_eq {s : task.Share} {m : Party.Share} (h : ShareIs s m) : share s = m := by
  obtain ⟨a, c, i, w, s1, l⟩ := m
  have hw : (share s).wide = w := by have := h.wide; unfold share; cases hf : s.form <;> cases w <;> simp_all
  rw [← hw, share, sharing_eq h.sharing, h.committee, h.party, values_eq h.s1, h.link]
theorem Stock.sizes {κ : Party.Fixed} (h : Stock κ) (s : Bytes) : (κ.keygen s).1.length = 2592 ∧ (κ.keygen s).2.length = 4896 := by
  rw [h.keygen]
  rcases e : Fips204.keyGen Fips204.ml87 Fips204.real Mldsa.used s with _ | k
  · exact ⟨List.length_replicate, List.length_replicate⟩
  simp only [Fips204.keyGen, Fips204.keyGenInternal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨A, -, ⟨s1, s2⟩, -, rfl⟩ := e
  have cut (x : Bytes) (i n : ℕ) (hi : i + n ≤ 128) : (Fips204.part (Fips204.real.h x 128) i n).length = n := by
    rw [Fips204.part, List.length_take, List.length_drop, Fips204.h_length]; omega
  refine ⟨?_, (Fips204.skEncode_length _ (cut _ _ _ (by omega)) (cut _ _ _ (by omega)) (Fips204.h_length ..)).trans (by decide)⟩
  have len (w : Fips204.R) := (Fips204.simpleBitPack_length w (2 ^ (Fips204.bitlen (Fips204.q - 1) - Fips204.d) - 1)).trans
    (congrArg (32 * ·) Fips204.bitlens.2.1)
  simp only [Option.getD_some, Fips204.pkEncode, List.length_append, Fips204.length_flatMap_const _ _ _ len, Vector.length_toList]
  rw [cut _ _ _ (by omega)]
theorem Stock.short {κ : Party.Fixed} (h : Stock κ) (s : Bytes) : (κ.keygen s).1.length < 2 ^ 32 ∧ (κ.keygen s).2.length < 2 ^ 32 := by
  rw [(h.sizes s).1, (h.sizes s).2]; omega
/-- An identity that a Rust value holds. -/
def Fits (me : Party.Identity) : Prop := ∃ x, identity x [] = me
/-- A Rust share, read as the share that it is. -/
def Sound (h : Option task.Share) : Prop := ∀ s ∈ h, ShareIs s (share s)
theorem Sound.rel {h : Option task.Share} (hs : Sound h) : Option.Rel ShareIs h (h.map share) := by
  cases h; exacts [.none, .some (hs _ rfl)]

section Calls
variable [X : Ext] {O : Party.Oracles} {R : Bool → member.Member → Party.Member → Prop} (S : Simulates O R) (wide : Bool)
include S
theorem code_join {me : Party.Identity} (hm : Fits me) {c : Party.Committee} (hc : c.label.length = 32 ∧ c.origin.length = 64 ∧ c.parent.length = 64) (job i)
    {link fresh : Bytes} (hl : link.length = 64) (hf : fresh.length = 64) {held : Option task.Share} (hh : Sound held)
    (ho : ∀ s ∈ held.map share, s.link = link) :
    (Party.machine O H E Ends wide).join me c job i link (held.map share) fresh =
      ((code O wide).join me c job i link held fresh).map (fun y => (y.1.2, y.2)) ∧
    ∀ y, (code O wide).join me c job i link held fresh = some y → R true y.1.1 y.1.2 ∧ Party.Owns link y.1.2 ∧ y.1.2.Lists me := by
  have e0 : (held.map share).map (·.sharing) = held.map (sharing ·.sharing) := by cases held <;> rfl
  simp only [Party.machine, code, e0]
  generalize hm' : job.task c wide (held.map (sharing ·.sharing)) = m
  by_cases hp : ∃ a : task.Identity × task.Task × U32 × Array U8 64#usize × Array U8 64#usize,
      identity a.1 [] = me ∧ TaskIs a.2.1 m ∧ a.2.2.1.val = i ∧ bytes a.2.2.2.1.val = link ∧ bytes a.2.2.2.2.val = fresh ∧
        a.2.1.sharing = keyFor job held
  · obtain ⟨a, ea, h1, h2, h3, h4, h5, -⟩ := pick_some hp
    obtain ⟨r, er, hr⟩ := got_spec (S.join a.1 a.2.1 m a.2.2.1 a.2.2.2.1 held _ a.2.2.2.2 h2 hh.rel)
    rw [h1, h3, h4, h5, Party.joinOwn_eq ho] at hr
    rw [ea]
    generalize eq : Party.join O me m i link (held.map share) fresh = q at hr ⊢
    cases hr with
    | none => exact ⟨by simp [er], fun y e => by simp [er] at e⟩
    | some h => exact ⟨by simp [er, h.2], fun y e => by simp [er] at e; cases e; exact ⟨h.1, Party.owns_join eq, Party.lists_join eq⟩⟩
  · rw [pick, dif_neg hp]
    refine ⟨?_, fun y e => by simp at e⟩
    show _ = none
    unfold Party.join
    refine if_neg fun ⟨hv, hi, _⟩ => hp ?_
    obtain ⟨x, ex⟩ := hm
    obtain ⟨l, el⟩ := held_array 64#usize link hl
    obtain ⟨f, ef⟩ := held_array 64#usize fresh hf
    have hn : i < 2 ^ 32 := by
      have := hv.1.2.2.2.1
      simp only [Party.Committee.all, Party.upTo, List.mem_range'_1] at hi; omega
    obtain ⟨j, ej⟩ := held_u32 i hn
    have : ∃ t, TaskIs t m ∧ t.sharing = keyFor job held := by
      subst hm'
      cases job with
      | keygen => exact held_task _ hv hc (by simp [Party.Job.task]) (by simp [Party.Job.task]) none .none
      | sign n B w =>
        have hb := hv.2.2.2.2.2.2 rfl
        exact held_task _ hv hc (by simp [Party.Job.task]) (by simp only [Party.Job.task] at hb ⊢; omega)
          (held.map (·.sharing)) (by cases held; exacts [.none, .some (hh _ rfl).sharing])
    obtain ⟨t, ht, hs⟩ := this
    exact ⟨(x, t, j, l, f), ex, ht, ej, el, ef, hs⟩
theorem code_step (hW : Words64) {me : Party.Identity} (hm : Fits me) {x : member.Member × Party.Member} (hx : R true x.1 x.2) (hl : x.2.Lists me) {b : Bytes}
    (hb : b.length < 2 ^ 62) : ∃ x', (code O wide).step x me b = ((x.2.step O H E Ends (some me) b).1, x', (x.2.step O H E Ends (some me) b).2) ∧
      R true x' (x.2.step O H E Ends (some me) b).2 := by
  obtain ⟨i, ei⟩ := hm
  obtain ⟨s, es⟩ := held_slice b (by have := links_max hW; omega)
  obtain ⟨a, ea, h1, h2⟩ := pick_some (P := fun a : task.Identity × Slice U8 => identity a.1 [] = me ∧ bytes a.2.val = b) ⟨(i, s), ei, es⟩
  obtain ⟨r, er, hr⟩ := got_spec (S.step true x.1 x.2 (some a.1) a.2 hx nofun)
  obtain ⟨r1, r2⟩ := r
  replace hr : outcome (bytes ·.val) r1 = _ ∧ R true r2 _ := hr
  rw [Option.map_some, h1, h2, Party.stepOwn_some hl] at hr
  exact ⟨r2, by simp only [code, ea, Option.bind_eq_bind, Option.bind_some, er, Option.pure_def, Option.getD_some, hr.1], hr.2⟩
theorem code_approve (hW : Words64) {x : member.Member × Party.Member} (hx : R true x.1 x.2) {ctx m : Bytes}
    (hb : ctx.length + m.length < 2 ^ 62) : ∃ x', (code O wide).approve x ctx m = (x', x.2.approve O ctx m) ∧ R true x' (x.2.approve O ctx m) := by
  have := links_max hW
  obtain ⟨s, es⟩ := held_slice ctx (by omega)
  obtain ⟨t, et⟩ := held_slice m (by omega)
  obtain ⟨a, ea, h1, h2⟩ := pick_some (P := fun a : Slice U8 × Slice U8 => bytes a.1.val = ctx ∧ bytes a.2.val = m) ⟨(s, t), es, et⟩
  obtain ⟨r, er, hr⟩ := got_spec (S.own true x.1 x.2 a.1 a.2 hx (by rw [← bytes_length, h2]; omega))
  obtain ⟨r1, r2⟩ := r
  replace hr : _ ∧ R true r2 _ := hr
  rw [h1, h2] at hr
  exact ⟨r2, by simp only [code, ea, Option.bind_eq_bind, Option.bind_some, er, Option.pure_def, Option.getD_some], hr.2⟩
theorem code_take {x : member.Member × Party.Member} (hx : R true x.1 x.2) {held : Option task.Share} (hh : Sound held) :
    ∃ r x', (code O wide).take x held = (r, x', (x.2.takeShare (held.map share)).2) ∧ R true x' (x.2.takeShare (held.map share)).2 ∧
      r.map (fun a : task.Share × Bytes => (share a.1, a.2)) = (x.2.takeShare (held.map share)).1 ∧ Sound (r.map (·.1)) := by
  obtain ⟨r, er, hr⟩ := got_spec (S.take true x.1 x.2 held _ hx hh.rel)
  obtain ⟨r1, r2⟩ := r
  replace hr : Option.Rel _ r1 _ ∧ R true r2 _ := hr
  refine ⟨r1.map fun a => (a.1, bytes a.2.val), r2, by simp only [code, er, Option.elim_some], hr.2, ?_⟩
  obtain ⟨h1, -⟩ := hr
  generalize (x.2.takeShare (held.map share)).1 = q at h1 ⊢
  cases h1 with
  | none => exact ⟨rfl, nofun⟩
  | some h => exact ⟨congrArg some (Prod.ext (share_eq h.1) h.2), fun s hs => by cases hs; exact (share_eq h.1).symm ▸ h.1⟩
end Calls
end Refine.Gyre
