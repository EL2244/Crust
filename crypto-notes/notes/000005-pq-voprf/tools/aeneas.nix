# The Aeneas translator, from the checkouts that tools/toolchain.sh makes.
{ charon, aeneas }:
let
  op = (import ./nixpkgs.nix { }).ocamlPackages;
  src = name: path: builtins.path { inherit name; path = /. + path; filter = p: _: !builtins.elem (baseNameOf p) [ ".git" "target" ]; };
  ml = a: op.buildDunePackage ({ version = "pinned"; src = src "charon" charon; doCheck = false; env.DUNE_CACHE = "disabled"; } // a);
  names = ml { pname = "name_matcher_parser"; nativeBuildInputs = [ op.menhir ]; propagatedBuildInputs = with op; [ menhirLib ppx_deriving visitors zarith ]; };
  charon-ml = ml { pname = "charon"; propagatedBuildInputs = with op; [ names logs ppx_deriving unionFind visitors yojson zarith ]; };
in ml {
  pname = "aeneas";
  src = src "aeneas" aeneas;
  sourceRoot = "aeneas/src";
  propagatedBuildInputs = with op; [ charon-ml core_unix domainslib easy_logging ocamlgraph ppx_deriving_yojson progress ];
}
