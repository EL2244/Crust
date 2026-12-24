import MoulinHelped.Proof.LinkFindSliceRoute
import MoulinHelped.Proof.LinkMachCount
open Common.Hop MoulinHelped.Linking MoulinHelped.Linking.Mch
noncomputable section
namespace MoulinHelped.ByteBlame.Finding.Slice
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α β : Type} {N : ℕ} (k : Kit G)

def Off : Cell → Prop | .pub (.g w _) | .own (2, _, w, _) => ∀ b, w ≠ lab b | _ => True
abbrev NoSlice (p : Sh β) : Prop := Only Off p
theorem off_own (s : HiddenStore G) (x : Place) (h : ∀ b, x.2.2.1 ≠ lab b) : NoSlice (s.own x) := by
  have o : Off (.own x) := by obtain ⟨n, c, w, y⟩ := x; fin_cases n; exacts [trivial, trivial, h]
  unfold HiddenStore.own; split
  exacts [⟨o, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩, ⟨o, fun _ => trivial⟩]
theorem off_g (s : HiddenStore G) (w y) (h : ∀ b, w ≠ lab b) : NoSlice (s.ask (.g w y)) := by
  rw [HiddenStore.ask]; split
  exacts [off_own _ _ h, ⟨h, fun _ => trivial⟩]
theorem off_prf (n : Fin 3) (e w y) (h : n ≠ 2) : NoSlice (HiddenStore.prfAt n e w y) := by
  cases e
  · refine ⟨?_, fun _ => trivial⟩
    fin_cases n; exacts [trivial, trivial, (h rfl).elim]
  · exact ⟨trivial, fun _ => trivial⟩
theorem off_gAt (s : HiddenStore G) (e w y) (h : ∀ b, label w ≠ lab b) : NoSlice (s.gAt e w y) := by cases e; exacts [off_own _ _ h, off_g _ _ _ h]
theorem off_draws (s : HiddenStore G) (x h) (u : ∀ b, x.2.2.1 ≠ lab b) : NoSlice (s.draws x h) := by
  unfold HiddenStore.draws; split
  exacts [trivial, only_ite (only_map _ (off_own _ _ u)) fun _ => trivial]
theorem spot_off {x : StreamId} {y} (h : x.input = some y) : ∀ b, label y.1 ≠ lab b := by
  have : y.1 ∈ ["point", "deal", "show pad", "field pad", "round pad"] := by
    obtain ⟨u, q, i, j⟩ := x
    cases u <;> cases q <;> simp only [StreamId.input, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp
  revert this; generalize y.1 = w
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl | rfl) <;> decide
def Reads : SecretCall G → Prop | .ask _ | .commitHash .. => True | _ => False
theorem off_plain (s : HiddenStore G) (x : SecretCall G) (h : ¬ Reads x) : NoSlice (Linking.plain k s x) := by
  rcases x with f | y | ⟨y, n⟩ | _ | _ | _ | (c | key) | ⟨c, ct, n, x, y⟩ | ⟨c, ct, y⟩ | ⟨n, y⟩ | ⟨n, y⟩ | ⟨n, y, τ⟩ | ⟨n, key, y⟩ |
    ⟨n, y, c⟩ | ⟨n, x⟩ | ⟨n, y, r⟩ | _ | ⟨n, l⟩ | ⟨n, x | ⟨y, c⟩⟩
  case ask | commitHash => exact (h trivial).elim
  case hash => exact ⟨trivial, fun _ => trivial⟩
  case hedge | source | seed => trivial
  case nonce | enc.inr | wideMask => exact fun _ => trivial
  case enc.inl => exact only_ite (fun _ => trivial) trivial
  case outside => exact only_map _ (off_prf 0 _ _ _ (by decide))
  case tag | refused.inr => exact only_map _ (off_prf 1 _ _ _ (by decide))
  case check => exact only_ite trivial (only_map _ (off_prf 1 _ _ _ (by decide)))
  case dither => exact only_ite (fun _ => trivial) (only_map _ (only_each fun _ => off_gAt _ _ "dither" _ (by decide)))
  all_goals simp only [Linking.plain, HiddenStore.answer]
  · refine only_map _ ?_
    split
    exacts [only_bind (off_prf 0 _ _ _ (by decide)) fun _ => only_bind (off_prf 0 _ _ _ (by decide)) fun _ => trivial, trivial]
  · refine only_map _ ?_
    split
    exacts [only_map _ (off_prf 1 _ _ _ (by decide)), trivial]
  · rcases s.pairs.getD n (.inr []) with a | a
    exacts [off_draws _ _ _ (show ∀ b, label "pad" ≠ lab b by decide), only_map _ (off_prf 1 _ _ _ (by decide))]
  · rcases e : x.input with _ | y
    · trivial
    · rcases s.names.getD n (.inr []) with a | a
      exacts [off_draws _ _ _ (spot_off e), only_map _ (off_gAt _ _ _ _ (spot_off e))]
  · split
    · trivial
    · refine only_map _ ?_
      rename_i c _; rcases s.disclosed.lookup c with _ | x
      exacts [fun _ => trivial, trivial]
  · rcases e : x.input with _ | y
    · trivial
    · rcases s.names.getD n (.inr []) with a | a
      exacts [only_map _ ⟨spot_off e, fun _ => trivial⟩, only_map _ (off_gAt s (.inr a) y.1 y.2 (spot_off e))]
def Aside : Z → Prop | .inl _ => True | .inr c => Off c
theorem aside_cell {z : Z} (h : Aside z) : ¬ ∃ p : X × W N, z = cellOf p := by
  rintro ⟨⟨x, d | c⟩, rfl⟩ <;> exact h _ rfl
def Calm : StepCall G ⊕ SecretCall G → Prop | .inl _ => True | .inr x => ¬ Reads x
theorem aside_low (y : StepCall G ⊕ SecretCall G) (σ) (h : Calm y) : Only Aside (Linking.low k y σ) := by
  rcases y with x | x
  · refine only_map _ ?_
    unfold onOra; refine only_via (fun _ _ => ?_) (only_true _); exact ⟨trivial, fun _ => trivial⟩
  · refine only_map _ ?_
    unfold onCell; refine only_via (fun _ u => ?_) (only_map _ (off_plain k _ x h)); exact ⟨u, fun _ => trivial⟩
theorem calm_in {p : Low G β} (h : Only Mch.Inner p) : Only Calm p := h.mono fun
  | .inl _, _ => trivial
  | .inr x, u => by cases x <;> first | exact id | cases u
theorem calm_one (x : StepCall G) : Only Calm (bare x) := ⟨trivial, fun _ => trivial⟩
theorem calls_aside {p : Mc β} (h : Only Aside p) (n : ℕ) : Law.Calls Sum.isRight (p.via (route N)) n :=
  calls_only (only_via (fun z u => by
    obtain ⟨z', f, e, -, w⟩ := route_ask (N := N) z; rw [e]; exact ⟨w (aside_cell u), fun _ => trivial⟩) h) n
theorem plain_route {p : Mc β} {n} (h : Law.Plain (fun _ => true) p n) : Law.Plain (fun _ => true) (p.via (route N)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact h
  | ask z f ih =>
    obtain ⟨z', u, e, -⟩ := route_ask (N := N) z
    show Law.Plain _ ((route N z).bind _) _
    rw [e]; exact ⟨rfl, h.2.1, fun r => ih _ (h.2.2 _)⟩
theorem calls_plain {Z : Type} {V : Z → Type} (c : Z → Bool) {p : Prog Z V β} {n} (h : Law.Plain (fun _ => true) p n) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact h.elim
  | ask z f ih => exact ⟨(Bool.toNat_le _).trans h.2.1, fun r => Law.calls_mono (ih r (h.2.2 r)) (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
theorem plain_gAt (s : HiddenStore G) (e w y) : Law.Plain (fun _ => true) (onCell (s.gAt e w y)) 1 := by
  have one (x) : Law.Plain (fun _ => true) (onCell (s.own x)) 1 := by
    unfold HiddenStore.own; split <;> exact ⟨rfl, Nat.one_pos, fun _ => trivial⟩
  cases e
  · exact one _
  · simp only [HiddenStore.gAt, Sum.elim_inr]; rw [HiddenStore.ask]; split
    exacts [one _, ⟨rfl, Nat.one_pos, fun _ => trivial⟩]
theorem calls_below (x : Vault G) (σ : GameState G × HiddenStore G × Log) :
    Law.Calls Sum.isRight (((x.answer false).serve (Linking.low k) σ).via (route N)) 1 ∨ Vault.isOra x := by
  have calm (h : Only Calm (x.answer false)) : Law.Calls Sum.isRight (((x.answer false).serve (Linking.low k) σ).via (route N)) 1 ∨ Vault.isOra x :=
    .inl (calls_aside (only_serve (aside_low k) h _) 1)
  have pads (l : Link G) : Only Mch.Inner (l.pads false) :=
    only_map _ (only_mapM fun _ => only_seq (only_map _ (only_safely rfl)) (only_safely rfl))
  rcases x with z | _ | _ | ⟨j, t⟩ | ⟨c, ts, msg⟩ | ⟨l, r, p⟩ | l | ⟨l, b⟩ | ⟨x, free⟩ | ⟨l, c, ts, msg⟩ | ⟨c, r⟩ | l
  · exact .inr rfl
  · exact calm (only_map _ (calm_one _))
  · exact calm (only_map _ (calm_one _))
  · exact calm (calm_one _)
  · exact calm (calm_one _)
  · refine calm ?_
    simp only [Vault.answer]
    rcases l.runBelow with e | e
    · refine only_bind (calm_in (only_mapM fun j => only_seq (only_map _ (only_arc ..)) (only_arc ..))) fun _ => ?_
      have last (c : Prop) [Decidable c] (f : MoulinMajority.Vals → Low G (Response G)) (u : ∀ v, Only Calm (f v)) :
          Only Calm (if c then safely .wideMask >>= f else pure 0 >>= f) :=
        only_ite (only_bind (calm_in (only_safely rfl)) u) (only_bind (only_pure _) u)
      exact only_ite (only_bind (calm_in (only_mapM fun _ => only_safely rfl)) fun _ => last _ _ fun _ => calm_one _)
        (only_bind (only_pure _) fun _ => last _ _ fun _ => calm_one _)
    · exact only_ite (only_bind (calm_in (pads l)) fun _ => calm_one _) (calm_one _)
  · refine calm ?_
    simp only [Vault.answer]
    rcases l.runBelow with e | e
    · refine only_bind (calm_one _) fun y => ?_
      split
      exacts [calm_in (only_seq (only_map _ (only_seeds ..)) (only_keys ..)), trivial]
    · trivial
  · exact calm (calm_in (only_seeds ..))
  · by_cases h : Reads x
    · cases x <;> first | exact h.elim | exact .inr rfl | skip
      rename_i n key y
      have e : (Vault.answer false (.sec (.commitHash n key y) free)).serve (Linking.low k) σ = (fun u => (u.read 0 192, σ)) <$>
          onCell (σ.2.1.gAt (σ.2.1.names.getD n (.inr [])) (if key then "key" else "seed") y) := by
        refine (serve_one ..).trans ?_
        simp only [Linking.low, noted, Linking.plain, HiddenStore.answer, onCell, Hop.via_map, Functor.map_map]; rfl
      rw [e, Hop.via_map]
      exact .inl (Law.calls_map.2 (calls_plain _ (plain_route (plain_gAt ..))))
    · exact calm ⟨h, fun _ => trivial⟩
  · exact calm (only_bind (calm_in (pads l)) fun _ => calm_one _)
  · exact calm (calm_one _)
  · exact calm (calm_in (only_repad ..))
end MoulinHelped.ByteBlame.Finding.Slice
