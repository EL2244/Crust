import Refine.NunatakCores.Proof.Batch
import Refine.NunatakCores.Proof.Layout.Passes
import Refine.NunatakCores.Witness.Party
/-! # A holder joins a batch, and a coordinator watches it -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Classical
open Refine.NunatakCores.Proof Refine.NunatakCores.Witness Refine.SeedEngine.Batch.Proof

/-- Two of three with one block, in either form. -/
abbrev blockIn (on : Bool) : profile.Profile := { oneBlock with sealed := on }
theorem accepts {t on} (h : Serves t (blockIn on)) : Accepts (blockIn on) t 7#u32 oneOrder :=
  ⟨(row_sealed _ on).2 oneBlock_row, h, by simp [attempts, oneOrder, one_val],
    ⟨signs_zero.1, by show (members 7).card = 3; decide +kernel, by show members 3 ⊆ members 7; decide +kernel, by show 7 < 2 ^ 3; omega⟩,
    by simp [oneOrder, one_val, copies_val, oneBlock]⟩
/-- The engine takes the program of this order. -/
theorem passes (W : Words64) {t on} (h : Serves t (blockIn on)) : ∃ a, layout.Layout.new (blockIn on) t 7#u32 oneOrder = .ok (.Ok a) :=
  Pass.new_passes W (accepts h) (by simp [attempts, oneOrder, one_val])
theorem all_new : carries oneOrder = [[false, false]] := by simp [carries, oneOrder, one_val, copies_val]
/-- The request that lists the salt s at all places. -/
def asked (s : seed_engine.name.Salt) (body : alloc.vec.Vec U8) : seed_engine.name.Request :=
  ⟨s.kid, s.setup, 7#u32, 0#u32, body, copies 3 s.bytes (by omega)⟩
/-- Holder 0 starts a batch on this request, with a salt of its keys. -/
theorem starts_one (W : Words64) {sh k s on} (hp : sh.group.profile = blockIn on) (su : Suits sh k) (hj : sh.me = 0#usize)
    (s1 : s.kid = sh.group.kid) (s2 : s.setup = k.«name») (s3 : printOf k = saltPrint s) (body fresh) : Admits (asked s body) k s ∧
    ∃ l y, layout.Layout.new sh.group.profile k.terms 7#u32 oneOrder = .ok l ∧ start sh k s (asked s body) oneOrder [] fresh l = .ok y := by
  obtain ⟨sv, -, me, z⟩ := su
  rw [hp] at sv z
  obtain ⟨⟨l, P⟩, e⟩ := passes W sv
  obtain ⟨l', e', h⟩ := laid W (blockIn on) k.terms 7#u32 oneOrder (by simp [attempts, oneOrder, one_val])
  obtain rfl : l' = .Ok (l, P) := by rw [e] at e'; exact (by simpa using e' : _ = l').symm
  obtain ⟨tm, L, -, -, ga⟩ := h l P rfl
  have tg : targets (asked s body) = members 7 := by ext i; simp [targets, asked, members_zero]
  have k0 : k.me.val = 0 := by rw [me, hj]; rfl
  have A : Admits (asked s body) k s := by
    refine ⟨⟨rfl, rfl, s2, by simp [asked, members_zero], fun i a => ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [tg] at a; rw [sv.1]; show i < 3; revert i; decide +kernel
    · rw [tg, k0]; decide +kernel
    · rw [sv.2.1]; show 3 ≤ (members 7).card; decide +kernel
    · rw [tg]; simp only [asked, copies_val, List.length_replicate]; decide +kernel
    · rw [Refine.SeedEngine.place, k0]; simp [asked, copies_val]
  refine ⟨A, .Ok (l, P), ?_⟩
  rw [exists_and_left]
  refine ⟨hp ▸ e, ?_⟩
  unfold start
  dsimp only
  rw [if_neg, if_neg, Batch.start, if_pos ⟨A, tm, L.accepts.2.2.1, L.accepts.2.2.2, s3, ga k z⟩]
  · have c : ¬ (oneOrder.signers.val.testBit sh.me.val ∧ sh.group.profile.form = .Coarse) := by rw [hp]; simp [oneBlock, twoOfThree]
    simp only [c, if_false]
    exact ⟨_, rfl⟩
  · simp [tally, all_new, entries, asked, s1, me]
  · rintro ⟨a, ha, i, hi, n, -⟩
    obtain rfl : a = 0 := by simpa [attempts, oneOrder, one_val] using ha
    rw [hp] at hi
    have : i = 0 ∨ i = 1 := by simp [oneBlock] at hi; omega
    rcases this with rfl | rfl <;> simp [origins, all_new, isNew_origin] at n

/-- **Holder 0 of three joins a batch** of one attempt with new items, so the premises of Starts, Steps and Safe are met. -/
theorem joins_met (W : Words64) (aes : Cipher) : ∃ sh b y, FitShare sh ∧ Prepares sh b y ∧ Reaches aes sh y := by
  obtain ⟨sh, k, hs, hk, ⟨su, -⟩, hp, hj, -⟩ := share oneBlock oneBlock_row 0#usize (by decide)
  have plain : k.«seal» = none := by simpa [hp, oneBlock, twoOfThree] using su.2.2.2
  let s : seed_engine.name.Salt := ⟨sh.group.kid, k.«name», zero64, none⟩
  obtain ⟨-, l, ⟨y, out⟩, e, st⟩ := starts_one W (on := false) (s := s) hp su hj rfl rfl (by simp [printOf, saltPrint, plain, s]) (.new U8)
    (bytes (Array.repeat 48#usize 0#u8).val)
  obtain ⟨r, -, l', e', m⟩ := spec_imp_exists (starts_holds W sh k s (asked s (.new U8)) oneOrder (.from [] (by simp)) (.from [] (by simp))
    (Array.repeat 48#usize 0#u8) hk (by simp [asked]) (by simp [attempts, oneOrder, one_val]) (by simp) (by simp))
  obtain rfl : l' = l := Result.ok_injective (e'.symm.trans e)
  simp only [Slice.from_val, List.filterMap_nil, st] at m
  cases r with
  | Err _ => exact m.elim
  | Ok a => exact ⟨sh, a.1, y, hs, m.1, .start k s (asked s (.new U8)) oneOrder [] _ l' y out hk (by simp [asked]) (by simp [attempts, oneOrder, one_val]) (by simp) e st⟩

/-- **The coordinator watches this batch**, so the premises of OnWatch are met. -/
theorem watches_met (W : Words64) : ∃ g w y, FitGroup g ∧ Watches g.profile w y ∧ Sees g y := by
  obtain ⟨sh, k, hs, hk, ⟨⟨sv, -, -⟩, -⟩, hp, -⟩ := share oneBlock oneBlock_row 0#usize (by decide)
  let q : seed_engine.name.Request := ⟨zero64, zero64, 7#u32, 0#u32, .new U8, .new _⟩
  obtain ⟨⟨l, P⟩, e⟩ := passes W (on := false) (hp ▸ sv)
  change layout.Layout.new oneBlock _ _ _ = _ at e
  have ho : attempts oneOrder ≤ 64 := by simp [attempts, oneOrder, one_val]
  obtain ⟨r, -, l', e', m⟩ := spec_imp_exists ((onWatch_holds W sh.group hs.group).1 k.terms q oneOrder (.from [] (by simp)) (.from [] (by simp)) ho
    (by simp [q]) (by simp [q]) (by simp) (by simp) (by simp))
  obtain rfl : l' = .Ok (l, P) := by rw [hp, e] at e'; exact (by simpa using e' : _ = l').symm
  simp only [Slice.from_val, List.map_nil] at m
  obtain ⟨y, hy⟩ : ∃ y, watch q oneOrder [] [] (.Ok (l, P)) = .ok y := by
    unfold watch
    dsimp only
    rw [if_pos (by simp [tally, all_new, entries])]
    exact ⟨_, rfl⟩
  rw [hy] at m
  cases r with
  | Err _ => exact m.elim
  | Ok w => exact ⟨sh.group, w, y, hs.group, m, .start k.terms q oneOrder [] [] _ y ho (hp ▸ e) hy⟩

end Refine.NunatakCores.Prep
