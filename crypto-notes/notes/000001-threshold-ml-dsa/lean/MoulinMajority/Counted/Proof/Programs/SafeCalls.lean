import MoulinMajority.Counted.Proof.Programs.SafeHeads
import MoulinMajority.Counted.Proof.Programs.SafeParts
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Programs.Safe
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

theorem hash_made : Made 100 (Does k .hash false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j y v s t hj hv hs => ?_, ?_⟩
  · have : Has (safeAt j) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨u, rfl, hu⟩ : ∃ u, v = pair (num 10) u ∧ sized (big β) y u := ⟨_, tagged hv.1, hv.2⟩
    have : Has (sized (big β)) y u := ⟨hu⟩
    apply exLe
    · apply onAsk (exFun (x := false) (f := .hash y) (evPair (ev_num 0 1) (Ev.want (e := y) (r := sized (big β)))) rfl (by unfold big; simp only [cond]; omega))
      exact fun z => exRet (evBoth ((ev_snd z.ok).as fun _ p => ⟨p, List.length_ofFn⟩) (same s))
    · norm_num [wd_eq, size_lit, fee, big]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem blank_made : Made 100 fun c => Does k (fun x : Bytes × ℕ => .hedge x.1 x.2) false fee c ∧ Does k (fun _ : Unit => .source) false fee c :=
  ⟨.pair (.num 0) .snd, ⟨fun E β π L δ φ j y v s t hj hv hs => have : Has (safeAt j) s t := ⟨hs⟩
    exLe (exPure (evBoth ⟨_, _, rfl, trivial, le_rfl⟩ (same s))) (by norm_num [fee]; omega),
    fun E β π L δ φ j y v s t hj hv hs => have : Has (safeAt j) s t := ⟨hs⟩
    exLe (exPure (evBoth ⟨_, _, rfl, trivial, le_rfl⟩ (same s))) (by norm_num [fee]; omega)⟩, by decide +kernel⟩
theorem nonce_made : Made 1000 (Does k (fun _ : Unit => .nonce) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j y v s t hj hv hs => ?_, ?_⟩
  · have : Has (safeAt j) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    apply exLe
    · apply exAs ((·, s) <$> fresh 64); · rfl
      apply exMap (exFresh 64)
      exact fun z => evBoth ((ev_snd z.ok).as fun _ p => ⟨sized_le (by decide) p.1, p.2⟩) (same s)
    · norm_num [wd_eq, size_lit, fee, big]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem seed_made : Made 1000 (Does k (fun _ : Unit => .seed) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j y v s t hj hv hs => ?_, ?_⟩
  · have : Has (safeAt j) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    apply exLe
    · apply exAs ((fun x => (s.names.length, { s with names := s.names ++ [x] })) <$> fresh 64); · rfl
      apply exMap (exFresh 64)
      exact fun z => evBoth Ev.want (addName ((ev_snd z.ok).as fun _ p => sized_le (by decide) p.1) hj)
    · norm_num [wd_eq, size_lit, fee, big]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem encHost_made : Made 1000 (Does k (fun h => .enc (.inl h)) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j h v s t hj hv hs => ?_, ?_⟩
  · have : Has (safeAt j) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain rfl : v = pair (num 15) (pair (num 0) (code h)) := (tagged hv.1).trans (congrArg _ hv.2.1)
    have : Has (sized 257) h (code h) := ⟨seat_sized (E := E) h⟩
    apply exLe
    · apply exAs (fresh 32 >>= fun _ => (fun o : Option (Bytes × Bytes) => o.elim (none, s) fun x =>
        (some (x.1, s.kems.length), { s with kems := s.kems ++ [x.2] })) <$> Safe.ringed (.enc h))
      · exact congrArg (Prog.draw _) (funext fun _ => congrArg (Prog.ask _) (funext fun o => by cases o <;> rfl))
      apply exBind (exFresh 32)
      intro _
      apply exMap (exEnc Ev.want)
      intro z
      apply Ev.caseOption (fun o : Option (Bytes × Bytes) => o.elim (none, s) fun x =>
        (some (x.1, s.kems.length), ({ s with kems := s.kems ++ [x.2] } : Safe G))) (ev_snd z.ok)
      · exact evBoth evNone (same s)
      · exact fun x => evBoth Ev.want (addKem Ev.want hj)
    · norm_num [wd_eq, size_lit, fee, big]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem encKey_made : Made 1000 (Does k (fun y => .enc (.inr y)) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j y v s t hj hv hs => ?_, ?_⟩
  · have : Has (safeAt j) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain rfl : v = pair (num 15) (pair (num 1) (code y)) := (tagged hv.1).trans (congrArg _ hv.2.1)
    have : Has (sized (2 ^ 14)) y (code y) := ⟨rfl, (le_pair hv.2.2).2⟩
    apply exLe
    · apply exAs ((fun c : Bytes => (fun x : Bytes × Coins => (some (x.1, s.kems.length), { s with kems := s.kems ++ [List.ofFn x.2] }))
        (k.K.enc y (c.getD · 0))) <$> fresh 32); · rfl
      apply exMap (exFresh 32)
      intro z
      apply Ev.keep (ev_enc (y := y) (x := (z.a.getD · 0)) (b := 2 ^ 14) Ev.want (Ev.ofList ((ev_snd z.ok).as fun _ p => p.1)
        (List.ext_getElem (by simp [z.ok.2]) fun i h h' => by rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ h')) (by norm_num))
      intro u hu
      generalize k.K.enc y (z.a.getD · 0) = x at hu ⊢
      have : Has (_root_.Cost.both (sized (2 ^ 14)) (sized 258)) x u :=
        ⟨Sub.out (r := _root_.Cost.both (sized (2 ^ 14)) (sized (2 ^ 14))) _ _ (Sub.out (r := sized (2 ^ 14)) _ _ hu)⟩
      exact evBoth Ev.want (addKem evCode hj)
    · norm_num [wd_eq, size_lit, fee, big]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem pair_made : Made 8000 (Does k (fun x : Party G × Bytes × ℕ × List Bytes × List Bytes =>
    .pair x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j ⟨h, ct, n, x, y⟩ v s t hj hv hs => ?_, ?_⟩
  · have : Has (safeAt j) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has (sized (2 ^ 14)) ct a := ⟨ha⟩
    have : Has (cnt) n b := ⟨hb⟩
    have : Has (sized (big β)) x c := ⟨hc.1⟩
    have : Has (sized (big β)) y d := ⟨hd.1⟩
    have : Has (sized 257) h (code h) := ⟨seat_sized (E := E) h⟩
    apply exLe
    · apply exBind (exDec Ev.want Ev.want)
      intro key
      apply exBind (exPrf' Ev.want Ev.want (encLong (Ev.want (e := x) (r := sized (big β))) hc.2) long_le)
      intro u
      apply exBind (exPrf' Ev.want Ev.want (encLong (Ev.want (e := y) (r := sized (big β))) hd.2) long_le)
      exact fun u' => exPure (evBoth Ev.want (addPair evCode hj))
    · norm_num [wd_eq, size_lit, fee, big]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem outside_made : Made 4000 (Does k (fun x : Party G × Bytes × List Bytes => .outside x.1 x.2.1 x.2.2) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j ⟨h, ct, y⟩ v s t hj hv hs => ?_, ?_⟩
  · have : Has (safeAt j) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, b, rfl, ha, hb⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has (sized (2 ^ 14)) ct a := ⟨ha⟩
    have : Has (sized (big β)) y b := ⟨hb.1⟩
    have : Has (sized 257) h (code h) := ⟨seat_sized (E := E) h⟩
    apply exLe
    · apply exBind (exDec Ev.want Ev.want)
      intro key
      apply exMap (exPrf' Ev.want Ev.want (encLong (Ev.want (e := y) (r := sized (big β))) hb.2) long_le)
      exact fun u => evBoth evCode (same s)
    · norm_num [wd_eq, size_lit, fee, big]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem run_made : Made 4000 (Does k (fun x : ℕ × List Bytes => .run x.1 x.2) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j ⟨n, y⟩ v s t hj hv hs => ?_, ?_⟩
  · have : Has (safeAt j) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, b, rfl, ha, hb⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has (cnt) n a := ⟨ha⟩
    have : Has (sized (big β)) y b := ⟨hb.1⟩
    apply exLe
    · apply exMap (exPrf' Ev.want Ev.want (encLong (Ev.want (e := y) (r := sized (big β))) hb.2) long_le)
      exact fun u => evBoth Ev.want (addName evCode hj)
    · norm_num [wd_eq, size_lit, fee, big]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem tag_made : Made 4000 (Does k (fun x : ℕ × List Bytes => .tag x.1 x.2) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j ⟨n, y⟩ v s t hj hv hs => ?_, ?_⟩
  · have : Has (safeAt j) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, b, rfl, ha, hb⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has (cnt) n a := ⟨ha⟩
    have : Has (sized (big β)) y b := ⟨hb.1⟩
    apply exLe
    · apply exMap (exPrf' Ev.want Ev.want (encLong (Ev.want (e := y) (r := sized (big β))) hb.2) long_le)
      exact fun u => evBoth evCode (same s)
    · norm_num [wd_eq, size_lit, fee, big]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem check_made : Made 4000 (Does k (fun x : ℕ × List Bytes × Bytes => .check x.1 x.2.1 x.2.2) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j ⟨n, y, τ⟩ v s t hj hv hs => ?_, ?_⟩
  · have : Has (safeAt j) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has (cnt) n a := ⟨ha⟩
    have : Has (sized (big β)) y b := ⟨hb.1⟩
    have : Has (sized β) τ c := ⟨hc⟩
    apply exLe
    · apply exMap (exPrf' Ev.want Ev.want (encLong (Ev.want (e := y) (r := sized (big β))) hb.2) long_le)
      exact fun u => evBoth (Ev.bool (p := τ = u.a.read 0 32) Ev.wantCode decide_eq_true_iff) (same s)
    · norm_num [wd_eq, size_lit, fee, big]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem brief_made : Made 5000 (Does k (fun x : ℕ × Bool × List Bytes => .commitHash x.1 x.2.1 x.2.2) false fee) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j ⟨n, key, y⟩ v s t hj hv hs => ?_, ?_⟩
  · have : Has (safeAt j) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, b, rfl, ha, hb⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has (cnt) n a := ⟨ha⟩
    have : Has (sized (big β)) y b := ⟨hb.1⟩
    have : Has (sized 2) key (code key) := ⟨rfl, Small.out key⟩
    apply exLe
    · apply exMap (exG' (evIte inferInstance (fun _ => Ev.want) fun _ => Ev.want) (Ev.encodeCons (encOne Ev.want)
        (encLong (Ev.want (e := y) (r := sized (big β))) hb.2)) longer_le)
      exact fun u => evBoth evCode (same s)
    · norm_num [wd_eq, size_lit, fee, big]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem show_made : Made 200 (Does k (fun x : ℕ × List Disclosure => .disclose x.1 x.2) false fun _ _ => 2 ^ 15) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j ⟨n, y⟩ v s t hj hv hs => ?_, ?_⟩
  · have : Has (safeAt j) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, b, rfl, ha, -⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has cnt n a := ⟨ha⟩
    apply exLe
    · exact exPure (evBoth Ev.want (same s))
    · norm_num
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Safe
