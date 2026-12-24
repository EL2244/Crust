# The pinned package set. tools/pkg prints the path of a package.
{ system ? builtins.currentSystem }:
let pin = (builtins.fromTOML (builtins.readFile ./pins.toml)).nixpkgs;
in import (builtins.fetchTarball { inherit (pin) url sha256; }) { inherit system; config = { }; overlays = [ ]; }
